"""Check archived TUF authorizations and both RFC 3161 responses offline."""
import base64
import datetime as dt
import json
import os
import subprocess
import tempfile
from pathlib import Path

from cryptography import x509
from cryptography.hazmat.primitives.serialization import Encoding
from tuf.api.metadata import Metadata

import stamp
from stamp import require

POLICY = "1.3.6.1.4.1.57264.2"
# Bootstrap hashes pin exact bytes from the documented public root histories.
ISSUERS = {
    "sigstore": (
        "timestamp.sigstore.dev",
        "https://tuf-repo-cdn.sigstore.dev/",
        10,
        "836bff947925edfc23eb9ce17af66fb1e43bb5e2bdd240520985ae52b585eae9",
    ),
    "github": (
        "timestamp.githubapp.com",
        "https://tuf-repo.github.com/",
        1,
        "b73aa59b16d2c4989de18e402e168183d0e58f8cf9249d7cb4dd0d1774830c6e",
    ),
}


def trust_list(folder, name, epoch):
    """Offline verification of the four top-level TUF roles at the receipt time."""
    _, _, initial, pin = ISSUERS[name]
    history = folder / "root_history"
    parent = None
    for version in range(initial, initial + 256):
        path = history / f"{version}.root.json"
        if not path.exists():
            break
        data = path.read_bytes()
        if parent is None:
            require(stamp.digest(data).hex() == pin, "bootstrap mismatch")
        role = Metadata.from_bytes(data)
        require(role.signed.version == version, "TUF root version")
        if parent is not None:
            parent.signed.verify_delegate("root", role.signed_bytes, role.signatures)
        role.signed.verify_delegate("root", role.signed_bytes, role.signatures)
        parent = role
    require(parent is not None and parent.signed.expires.timestamp() > epoch, "expired or missing root")
    previous = None
    for key in ("timestamp", "snapshot", "targets"):
        data = (folder / f"{key}.json").read_bytes()
        role = Metadata.from_bytes(data)
        require(role.signed.type == key and role.signed.expires.timestamp() > epoch, "expired TUF role")
        parent.signed.verify_delegate(key, role.signed_bytes, role.signatures)
        if previous:
            link = previous.snapshot_meta if key == "snapshot" else previous.meta["targets.json"]
            require(link.version == role.signed.version, "TUF version mismatch")
            link.verify_length_and_hashes(data)
        previous = role.signed
    data = (folder / "trusted_root.json").read_bytes()
    previous.targets["trusted_root.json"].verify_length_and_hashes(data)
    return json.loads(data)["timestampAuthorities"]


def approved_chain(entries, name, signer, issued):
    hostname = ISSUERS[name][0]
    for entry in entries:
        if entry.get("uri") not in (hostname, f"https://{hostname}/api/v1/timestamp"):
            continue
        window = entry["validFor"]
        if dt.datetime.fromisoformat(window["start"]).timestamp() > issued:
            continue
        if "end" in window and issued >= dt.datetime.fromisoformat(window["end"]).timestamp():
            continue
        chain = [
            x509.load_der_x509_certificate(base64.b64decode(c["rawBytes"], validate=True))
            for c in entry["certChain"]["certificates"]
        ]
        if len(chain) >= 2 and chain[0] == signer:
            return chain
    raise ValueError("signer missing or withdrawn for the timestamp interval")


def signer_of(reply):
    token = stamp.ts("-reply", "-in", "/dev/stdin", "-token_out", data=stamp.small(reply))
    with tempfile.TemporaryDirectory() as work:
        out = Path(work) / "signer.pem"
        # Identify the actual CMS signer, even when the reply carries extra certificates.
        # OpenSSL ts independently verifies the signature and chain below.
        subprocess.run(
            [
                "openssl",
                "cms",
                "-verify",
                "-binary",
                "-inform",
                "DER",
                "-noverify",
                "-signer",
                out,
                "-out",
                os.devnull,
            ],
            input=token,
            capture_output=True,
            check=True,
            timeout=15,
        )
        (signer,) = x509.load_pem_x509_certificates(out.read_bytes())
        return signer


def validate(checked, name, receipt, live=None, sent=None, received=None):
    reply = receipt / "response.tsr"
    signer = signer_of(reply)
    info = stamp.ts("-reply", "-in", "/dev/stdin", "-text", data=stamp.small(reply))
    issued = stamp.issuance_time(info.decode("ascii", "replace").splitlines())
    entries = trust_list(receipt / "trust", name, issued)
    chain = approved_chain(entries, name, signer, issued)
    if live is not None:
        require(approved_chain(live, name, signer, issued) == chain, "chain replaced")
    if sent is not None:
        require(sent - 120 <= issued <= received + 120, "unexpected authority clock")
    with tempfile.TemporaryDirectory() as work:
        root = Path(work) / "root.pem"
        root.write_bytes(chain[-1].public_bytes(Encoding.PEM))
        middle = None
        if len(chain) > 2:
            middle = Path(work) / "intermediates.pem"
            middle.write_bytes(b"".join(c.public_bytes(Encoding.PEM) for c in chain[1:-1]))
        result = stamp.verify_request(
            checked, POLICY, reply, root, middle, historical_time=issued if sent is None else None
        )
    require(
        any(
            line == "Accuracy: 0x01 seconds, unspecified millis, unspecified micros"
            for line in result["tsa"]
        ),
        "unreviewed accuracy",
    )
    result.update(
        authority=name,
        issued_utc=dt.datetime.fromtimestamp(issued, dt.UTC).isoformat(),
        signer_sha256=stamp.digest(signer.public_bytes(Encoding.DER)).hex(),
        revocation="TUF signer and interval checked. No OCSP or CRL query.",
        current_list_checked=live is not None,
    )
    return result
