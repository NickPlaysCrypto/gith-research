"""Offline research receipts. No network, no signing key, no change to the source."""

import email.utils
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

VERSION = "gith-evidence-v1"
DIGEST = re.compile(r"[a-f0-9]{64}")
LABEL = re.compile(r"[a-zA-Z0-9][a-zA-Z0-9_.-]{0,159}")
LIMIT = 1_000_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def label(value):
    require(isinstance(value, str) and LABEL.fullmatch(value), "invalid evidence label")
    return value


def small(path):
    require(path.is_file() and not path.is_symlink() and 0 < path.stat().st_size <= LIMIT,
            "invalid receipt file")
    return path.read_bytes()


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")


def digest(data):
    return hashlib.sha256(data).digest()


def recover(leaf, index, size, siblings):
    require(
        type(size) is int and type(index) is int and 0 <= index < size <= LIMIT, "bad batch position"
    )
    require(isinstance(siblings, list), "bad path")
    position = 0
    while size > 1:
        if (index ^ 1) < size:
            require(
                position < len(siblings)
                and isinstance(siblings[position], str)
                and DIGEST.fullmatch(siblings[position]),
                "missing or malformed sibling",
            )
            other = bytes.fromhex(siblings[position])
            leaf = digest(b"\x01" + (other + leaf if index % 2 else leaf + other))
            position += 1
        index //= 2
        size = (size + 1) // 2
    require(position == len(siblings), "extra sibling")
    return leaf


def ts(*args, data=b""):
    result = subprocess.run(
        ["openssl", "ts", *args],
        input=data,
        capture_output=True,
        check=False,
        timeout=30,
        env={"PATH": os.pathsep.join(os.get_exec_path()), "LC_ALL": "C", "OPENSSL_CONF": os.devnull},
    )
    require(result.returncode == 0, f"OpenSSL {args[0]} failed")
    return result.stdout


def query(root, policy, *opts):
    require(
        re.fullmatch(r"[012](?:\.(?:0|[1-9][0-9]*)){2,30}", policy), "expected numeric TSA policy OID"
    )
    return ts("-query", "-sha256", "-digest", root.hex(), "-cert", "-tspolicy", policy, *opts)


def check_query(root, request, policy):
    # Compare the full OpenSSL rendering, including imprint and policy, except
    # for the fresh nonce. OpenSSL also checks the actual DER against the reply.
    nonce = rb"(?m)^Nonce: 0x[0-9a-fA-F]{1,16}$"
    actual = ts("-query", "-in", "/dev/stdin", "-text", data=request)
    expected = query(root, policy, "-text")
    require(
        re.search(nonce, actual) and re.sub(nonce, b"", actual) == re.sub(nonce, b"", expected),
        "request does not match evidence or expected policy",
    )
    require(ts("-query", "-in", "/dev/stdin", data=request) == request, "noncanonical request")


def issuance_time(fields):
    # OpenSSL renders GMT with optional fractional seconds. Retain those in
    # the report. Certificate validity in -attime has one-second resolution.
    (stamp,) = [s for s in fields if s.startswith("Time stamp: ")]
    match = re.fullmatch(
        r"Time stamp: ([A-Z][a-z]{2}) +([0-9]{1,2}) (\d\d:\d\d:\d\d)(?:\.\d+)? (\d{4}) GMT", stamp
    )
    require(match, "unrecognized time format")
    month, day, clock, year = match.groups()
    return int(email.utils.parsedate_to_datetime(f"{day} {month} {year} {clock} GMT").timestamp())


def verify_request(checked, policy, response, ca, intermediates=None, *, historical_time=None):
    root, request, count, size = checked
    reply = small(response)
    require(ts("-reply", "-in", "/dev/stdin", data=reply) == reply, "noncanonical reply")
    with tempfile.TemporaryDirectory() as tmp:
        q = Path(tmp) / "request.tsq"
        q.write_bytes(request)
        options = ("-in", "/dev/stdin", "-CAfile", str(ca.resolve(strict=True)), "-auth_level", "2")
        if intermediates:
            options += ("-untrusted", str(intermediates.resolve(strict=True)))
        # Historical replay requires an externally authenticated signer and policy.
        when = () if historical_time is None else ("-attime", str(historical_time))
        ts("-verify", "-queryfile", str(q), *options, *when, data=reply)
        info = ts("-reply", "-in", "/dev/stdin", "-text", data=reply).decode("ascii", errors="replace")
        fields = [
            s for s in info.splitlines() if s.startswith(("Time stamp:", "Accuracy:", "Serial number:"))
        ]
        require(len(fields) == 3, "unexpected OpenSSL timestamp details")
        require(historical_time is None or historical_time == issuance_time(fields), "time mismatch")
        ts("-verify", "-digest", root.hex(), "-attime", str(issuance_time(fields)), *options, data=reply)
    return {
        "status": "signature-and-inclusion-verified",
        "checked": count,
        "batch_size": size,
        "root": root.hex(),
        "policy": policy,
        "tsa": fields,
        "revocation": "unchecked",
    }
