# Separate proof packages

[Verification](../VERIFY.md) · [Source credits](../SCOPE.md) · [Upstream license](LICENSE) · [Notices](NOTICE)

The files here retain distinct module namespaces and build requirements. Do not combine the same-named modules into a single library.

## Group testing

The [inclusive cutoff](cutoff/Inclusive262.lean) uses the stated worst-case decision-tree model. The proof sources include generated profile modules. The local import graph was checked for missing dependencies and cycles. The publication pass did not rebuild the entire 445-file cutoff project. The separate 25-file [crossing argument](crossings/) was rebuilt.

```sh
lake env python3 -B replay.py --certificates crossings
lake env python3 -B replay.py --certificates --jobs 2 cutoff
```

The second command can be substantially more expensive. The [five-triple note](../notes/testing/five/README.md) describes a later development with additional generated graphs outside these packages.

## Erdős 542

[Finite range and replay instructions](finite542/README.md). This source bundle targets R3.H1 and a pinned Formal Conjectures checkout. Preserve the [parent reduction](finite542/OMAReductions/R_Erdos542_erdos_542_variants_only_two_R3.lean) and its credits to ivillar and mrnato255. The original modular proof check was reported separately. The finite interval leaves the larger cases open.

## A234504

[Compact replay](divisors/replay/rebuild.py) · [Conclusion](divisors/replay/NewFinal.lean) · [Short cycles](divisors/Extraction.lean) · [Problem](https://lefttosolve.com/p/oeis-a234504)

The short replay needs a C compiler and GMP headers and libraries. Supply a fresh output directory. Run this from the archive root.

```sh
lake env python3 -B certificates/divisors/replay/rebuild.py --output ./sun-check --jobs 2
```

This checks the divisor cover, all 53 short cycles, 16 split cases and one long witness. Full generation with `--full` requires 6,975 long witnesses and substantial disk and CPU resources. The optional `--statement` wrapper requires the matching upstream file. The additional sources beside the replay directory study alternate certificate constructions. They are separate from the compact replay. Credit csjune for the candidate and consult the [public calculation](https://github.com/NickPlaysCrypto/open-math-agents/tree/4a6757afd962d84cb6d8f7316df8198b200f96f0/evidence/oeis-a234504).
