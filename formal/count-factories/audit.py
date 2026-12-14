"""Public source hash check adapted from the original audit.
For compilation use lake env python3 replay.py count-factories at repository root.
This subset checks file identity only.
"""
from pathlib import Path
import hashlib

HASHES = {
    "Blocks": "24d63842f88b10357287c3b7d5e2ac3ebffaa9553c9df958de46a36eab93b5f3",
    "Words": "56a248e450e54f97a5b9720b2a59b8e9b605d5c62141e5bfe9686ecf426da596",
    "Geometric": "7aa006a69c4615a2935e3eb5cc4ca39cc64d96885f74c7b15f4916c07c5bafb4",
    "Factory": "75c8a1245a62338770710398cfb5c0896c5cc0e4356ede8275a14de4a79f153a",
    "Caps": "86f97c9d036f0bbee51d872ae62f4a4ab5a4f4999f0115f796803f93c677e174",
    "Slices": "57e159ed9c1b3bc5e0db1c7668b98d875b494050e69ef2d61b549b31017811c3",
    "Budget": "290afc85b414ddba0001bfb27b972eecf91c6dc187d1ea49ba3c28bf3ff163ea",
    "Schedule": "c5c1b0347f386d496eade103791a514ac85f0f2a8fdd7b7fad45b02671723856",
    "Branches": "e29f168163520c00a80940cce7574273d016cd02fc67cc92194e0416fa285ccd",
    "Fast": "a98ef417f5ddcaf8dbcabd538c74a2708b9b0f2d7c174bfecee14ddae55aaf4b",
    "Tiles": "8ff19922cf053d7394710c13bbc60d119872a3f8b650b9cd166343a023756398",
    "Rays": "95f6bf46c4c366956f6341a1635446e23513f99b96d7700fe6df278ec74f7ebc",
    "Charts": "7ef840eac9fa58162d19c20d2800adf94991b4ab48edb1664c611f4730eab77a",
    "Semilinear": "19d20b2c0354c398370ce4aef497b820978fa87fee2970bced068eeb006a8997",
    "Observables": "7fce68d0d2a8d46990135c8ab3ccc3811132e78f055ea30665b75a45914393f3",
    "Sensors": "ca703b222538ccc5ca7eccb695f6e2f55833c740ab8099719e199dd4eeea12c2",
    "Memory": "c639beb2331386b7d9e989a2434f7d4f5a0da25a804788a9b06fd1b8d3788aff",
    "Recurrence": "4454686a77886da654263528636d05596736ce7bdf21269b09b5127af5b97946",
    "TailSeries": "72e517bc1934c18691c40e00a676d1f05a82111d1819437d205928da420f561b",
    "Axis": "21a22f4c650251a52d895e4fcdef1b41708c11df92ab73a91b6d97f5506b666d",
    "Graph": "c9f707927a7483e97ab1f339a0a82b4f85c73bb7073d4d8c44ccc01e89d885db",
    "Discount": "c35e9ba15ad909cc752947602ced5ae2f31d2a0739d448d865ea240b6750c6e7",
    "Stack": "1ff7fcf2928b54592286ad61000e01aa27cd2344f62dda9a8993672bef954465",
    "Output": "255d7fdbb376397f9c9bfda10a9d38271071e6d952ba589b31fd4bca16a75cd8",
    "Lift": "0b987d98175158e0d3249fc4354cbc6d40836f1f9813257fcc866f76de3e9310",
    "RealQE": "7bcb9fd921e40453812fcf586786f8a7aad9b3a9fb8a8bbc18804c1e0d753680",
    "Project": "8ce5d5a3427563274aa55613cde4155d6cafd1d13b877af4170e2f8fca7c12e7",
    "Eliminate": "0098d69f89916c4d88a80569be74c9a2ca756d84640df4e4aa9b28db8b836143",
    "Algebraic": "7630afacf0b9c5af06653801473164a41f571a168d547f1c4628d8673c0641ad",
    "Uniqueness": "ed7f30e2ff7f3fe8529d2dc4992a2bae2dce7677fd7b4f5faa79f9369d515033",
    "Formal": "e52c34a788d007e8e728df4ff1dfc20511d9e9e456a35b4ace6d58f586e02e33",
    "Quotient": "1f3d6b32215094452fd020082dbc97faa2c7f83e72282351d7f3135d5daae38b",
    "DerivativeSpan": "75fa2e0cc0fa566ad4844b98651ab73ef73d5c21c6f18410c5918bc9c860790d",
    "DFinite": "b429677fb7e97aa0f4e56141565dc5800c32d4e42c3687188d3fbb6a1ca4bef5",
    "Euler": "bf23e4ce28447053a6b08c6c50d9ac25acd8f367e64c48fad5dce6bf98907b2a",
    "Isolated": "0064ffdfa34135d60861adbb81ef0e188469530b7e38c6d97bc3602e5bfded45",
    "Sparse": "09ce2ed1d0324d43412638c00554fcc8c65c63495b94a4901ad567411719181b"
}

if __name__ == "__main__":
    for stem, expected in HASHES.items():
        target = Path(__file__).with_name(stem + ".lean")
        if hashlib.sha256(target.read_bytes()).hexdigest() != expected:
            raise ValueError(stem)
    print(len(HASHES), "source hashes matched")
