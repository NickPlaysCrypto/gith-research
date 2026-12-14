# Erdős 542 finite-range proof

The conclusion proves the exact OMA reduction step `Erdos542.erdos_542.variants.only_two.R3.H1`. For every natural number from 12 through 250000, the reciprocal sum of every LCM-free set at that threshold is at most one. The upstream R3 reduction also has three further hypotheses covering larger thresholds.

## Reproduce

Use Lean 4.33.1 and a formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Mathlib dependencies. From that checkout, run the following, replacing the path in the second command with the extracted package directory.

```sh
lake build 'FormalConjectures.ErdosProblems.«542»'
lake env python3 /absolute/path/to/finite542/replay.py --jobs 3
```

The archive contains 362 proof modules, their dependency graph, the original OMA R3 parent source and a separate audit. The replay builds the included parent, compiles every module from source, then imports the conclusion into a fresh Lean process. The audit checks the root-qualified target and the three standard Lean axioms. Reducing the worker count lowers the memory required. The archive contains source only.

The low-range proof covers 12 through 1007. The remaining proof groups derive bounds for different minimum denominators and ranges of n. Every numerical anchor is checked against its Lean predicate. The soundness lemmas turn these checks into the reciprocal-sum bound, and Conclusion.lean combines the cases. Input computation does not discharge proof obligations.

The OMA four-case reduction and its local official-checker verdict are kept separately from the complete modular theorem.
