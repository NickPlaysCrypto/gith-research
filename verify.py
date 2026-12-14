"""Offline verification for an exported edition. Review the two root pins independently."""
import datetime as dt
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "verification"))
import authorities
import stamp
from stamp import require

def resolve(name):
    p = ROOT / name
    require(p.is_file() and p.resolve().is_relative_to(ROOT)
            and str(p.resolve().relative_to(ROOT)) == name, "invalid artifact path")
    return p

def file_hash(name):
    return hashlib.sha256(resolve(name).read_bytes()).hexdigest()

def packet(folder):
    members = json.loads((folder / "members.json").read_bytes())
    require(isinstance(members, list) and 0 < len(members) <= stamp.LIMIT, "bad batch")
    positions, names = set(), set()
    root = size = None
    for row in members:
        m = row["manifest"]
        require(set(m) == {"id","version","files","index","size","stage","salt"}
                and m["version"] == stamp.VERSION and stamp.DIGEST.fullmatch(m["salt"])
                and stamp.label(m["id"]) and stamp.label(m["stage"]), "invalid manifest")
        seen = row["disclosed"]
        require(seen and set(m["files"]) == set(seen) | {"event.json"}
                and "event.json" not in seen and stamp.DIGEST.fullmatch(m["files"]["event.json"]),
                "unexpected disclosure")
        for label, name in seen.items():
            require(stamp.label(label) and file_hash(name) == m["files"][label],
                    f"evidence changed at {name}")
            names.add(name)
        leaf = stamp.digest(b"\x00" + stamp.encode(m))
        current = stamp.recover(leaf,m["index"],m["size"],row["siblings"])
        if root is None:
            root, size = current, m["size"]
        require(root == current and size == m["size"] and m["index"] not in positions,
                "inconsistent membership")
        positions.add(m["index"])
    request = stamp.small(folder / "request.tsq")
    stamp.check_query(root, request, authorities.POLICY)
    bounds = []
    for authority in ("github","sigstore"):
        result = authorities.validate((root,request,len(positions),size),authority,folder/authority)
        # Use the end of the next second if OpenSSL reports a fractional second.
        seconds = 2 if any(x.startswith("Time stamp:") and "." in x for x in result["tsa"]) else 1
        bounds.append(dt.datetime.fromisoformat(result["issued_utc"]) + dt.timedelta(seconds=seconds))
    # Later upper bound is conservative if either one of the two authorities is honest.
    return root.hex(), max(bounds).isoformat(), names

def history():
    dates = {}
    for folder in sorted((ROOT / "receipts/earlier").iterdir()):
        root, bound, names = packet(folder)
        require(root == folder.name, "batch name mismatch")
        for name in names:
            require(name not in dates, "duplicate artifact")
            dates[name] = {"root":root,"existed_by_utc":bound}
    return dates

def verify():
    root, bound, files = packet(ROOT / "receipts/edition")
    require(files == {"EDITION.json"}, "wrong edition")
    edition = json.loads(resolve("EDITION.json").read_bytes())
    require(edition["format"] == "gith-research-1", "unknown edition")
    for name, digest in edition["files"].items():
        require(file_hash(name) == digest, f"edition mismatch at {name}")
    dates = history()
    require(dates == json.loads(resolve("earlier.json").read_bytes())
            and set(dates) <= edition["files"].keys(), "historical coverage mismatch")
    require({"earlier.json","catalog.json","README.md"} <= edition["files"].keys(),
            "missing catalog")
    print("Verified GitHub and Sigstore signatures. Edition root",root)
    print(len(edition["files"]),"listed files existed by",bound)
    print(len(dates),"files with earlier evidence in",
          len({e["root"] for e in dates.values()}),"batches")
    print("Only listed files are covered. Trust checked at issuance. No live revocation check.")

if __name__ == "__main__":
    verify()
