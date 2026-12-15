# Verification guide

[Archive](README.md) · [Scope and credit](SCOPE.md) · [Formal replay list](verification/builds.json)

This guide explains how to independently verify the timestamps, numerical replays, scientific dataset scripts, and Lean 4 proofs in the Ghost in the Harness digital science lab archive.

## Read the evidence label first

| Label | What to check |
| --- | --- |
| Lean source | Inspect the exact theorem and hypotheses. Check whether the file is in the build list or in a separate certificate package. |
| Working paper | A written argument open to review. Any formal component has its own boundary. |
| Conditional result | The stated assumptions or computational inputs remain necessary. |
| Observation | A sample, finite computation or simulation. Selection effects and numerical assumptions matter. |
| Reported result | The original study reports a result. This release lacks a full fresh replay. |
| Reusable method | An argument or diagnostic to try elsewhere after checking its premises. |
| Negative result | A counterexample or a failed route with a specified domain or budget. |
| Conjecture | A proposed claim or model for testing. |
| Correction | A revision that takes precedence over the specified earlier calculation. |

A related-work link may point to just one component. The timestamp next to a file refers to that file alone. The edition manifest covers the new summaries. Peer review, historical priority and official submission status require separate evidence.

## Verify the timestamps offline

Read [verify.py](verify.py), the [tree and OpenSSL code](verification/stamp.py) and the [trust policy](verification/authorities.py) before executing them. Check OpenSSL 3 with `openssl version`. Use Python 3.11 or later and the [pinned dependencies](requirements.txt). The archive was checked on macOS with Python 3.14. The verifier expects a Unix system with /dev/stdin. From the archive root the commands are

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py
```

Installation can use the network. Verification reads local files only. Compare the root pins below with independently trusted copies before relying on the results. The snapshot of this verifier is itself covered by the manifest. Use an independently reviewed copy when checking an untrusted checkout.

| Authority | Bootstrap metadata | SHA-256 |
| --- | --- | --- |
| Sigstore | [root 10](https://tuf-repo-cdn.sigstore.dev/10.root.json) | `836bff947925edfc23eb9ce17af66fb1e43bb5e2bdd240520985ae52b585eae9` |
| GitHub | [root 1](https://tuf-repo.github.com/1.root.json) | `b73aa59b16d2c4989de18e402e168183d0e58f8cf9249d7cb4dd0d1774830c6e` |

1. Hash the exact bytes of [EDITION.json](EDITION.json). Find its digest in [the disclosed leaf](receipts/edition/members.json). Then hash each file named in the edition. Extra files have no coverage. The new timestamp responses are outside the list to avoid self-reference.
2. Each leaf commits to a manifest with salt, file hashes, position and batch size. Encode it as sorted compact JSON with ASCII escapes. Hash a zero byte followed by this encoding. At each level hash byte 1 followed by the left and right child hashes, promoting an unmatched child unchanged. Compare the resulting root against the timestamp request. The sibling hashes disclose no sibling documents. The digest named event.json binds withheld source metadata. It is not a claim about its contents.
3. Check both [RFC 3161](https://www.rfc-editor.org/rfc/rfc3161.html) replies against the same root and original request, including policy and nonce. Verify the archived TUF root chain, role signatures, versions, expiry at issuance, trusted signer list, signer interval and timestamp certificate chain. No fresh revocation check is performed.
4. For each authority add its stated one-second accuracy to the signed time. Round a fractional second upward before adding that allowance. Use the later upper bound so the conclusion remains conservative if just one authority is honest. Repeat for [the earlier proofs](receipts/earlier/) and compare with [the index](earlier.json).
5. The result establishes existence by a time under the hash, signature and authority assumptions. The first timestamp may lag the research. A file may report a computation that never ran. The ledger cannot recover the exact time of discovery, establish authorship or determine priority.

## Repeat the science

[checks.py](checks.py) uses only the Python standard library. It tests the survey margins, an equal-sums identity, the 37 quartic patterns, a Fermat congruence grid, a truncated polynomial example, a voting profile and two geometry checks. The [2657 check](papers/quartic2657-audit/check_local.py) uses finite fields. It cannot verify the full Magma argument.

```sh
python3 -B checks.py
python3 -B papers/quartic2657-audit/check_local.py
python3 -B formal/count-factories/audit.py
(cd notes/horizons && python3 -B -m unittest test_model)
(cd papers/honeycomb-boundary/supplement && sh replay.sh)
```

The last command needs NumPy and a C++17 compiler. The quick replay uses stored high-width evidence. See the [full calculation](papers/honeycomb-boundary/README.md) for the more expensive option.

## Rebuild Lean modules

Use Lean 4.33.1 via elan, the supplied Lake manifest and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Install the pinned dependencies and fetch the matching Mathlib cache. Pick a group or omit group names for all of [formal](formal/).

```sh
lake exe cache get
lake env python3 -B replay.py additional
lake env python3 -B replay.py sphere astrometry
lake env python3 -B replay.py --jobs 2
lake env python3 -B replay.py --certificates crossings
```

The runner resolves the local imports in dependency order and writes fresh modules to temporary directories. Distinct groups can reuse module names. Allow substantial time and memory for Mathlib, the prime permutation argument and the larger certificates. The [build inventory](verification/builds.json) covers 357 files in formal and 25 in crossings, including the corrected Gaia sources. The publication run used an existing pinned Mathlib cache. These checks establish successful elaboration. They do not repeat every historical independent kernel, axiom or statement-fidelity audit.

The [transfer axiom inventory](verification/transfer-axioms.json) is a historical record matched to source hashes. For the new fixed-denominator inequalities, [Contrasts.lean](formal/additional/Contrasts.lean) prints the axioms of each theorem. Only standard Lean axioms were reported. See the [certificate guide](certificates/README.md) for the other projects.
