# Ghost in the Harness · Research archive

**201 research records** · [NPC discovery index](DISCOVERIES.md) · [16 original manuscript PDFs](papers/README.md) · [59 original research notes](notes/INDEX.md) · [Lean sources](formal/) · [Public submissions](submissions.md)

**Ghost in the Harness** is a digital science lab built on mathematical foundations. Working across nine disciplines (mathematics, physics, astronomy, computer science, biology, chemistry, earth science, engineering, and political science), the lab combines formal verification in Lean 4, exact mathematical bounds, and falsification-first checks on public scientific datasets.

This repository is the lab's versioned public research archive. It follows investigations from an initial construction or empirical screen to the point where a reader can check the proof or computation, locate a missing assumption, test where a model breaks, or apply the method in another field. Negative results, failed routes, corrections, and open conjectures are recorded alongside verified theorems. The [machine-readable catalog](catalog.json) gives each record a stable ID and an evidence label.

## How the lab works

- **Mathematical foundations.** Open conjectures, number theory, combinatorics, discrete geometry, and reusable proof methods checked by the Lean 4 kernel and independent replay scripts.
- **Theoretical and mathematical physics.** Formal theorems, spectral and inverse-problem bounds, and scaling obstructions that keep mathematical calculus strictly separate from physical interpretation.
- **Archival and empirical science.** Falsification-first screening and exact sensitivity checks across public datasets in astronomy (Gaia astrometry, CHIME/FRB), earth science (USGS SWOT), chemistry (MassBank), biology (USGS Breeding Bird Survey), engineering, and social choice.
- **Verifiable public record.** Every edition is cryptographically sealed with dual RFC 3161 timestamps, machine-checkable replay scripts, and explicit evidence labels separating formal proofs from observations and conjectures.

## Start with a question

- **Mathematics:** Why are the first five Fermat numbers prime? [The divisor argument](notes/factor/REPORT.md) forces a gap in the possible powers of two. [Inspect the Lean proof](formal/additional/Descent.lean) and see why the argument stops at 641.
- **Mathematical structure:** How much information has to cross a cut? [Grid strips](findings/strips.md#parity) give a full-rank example. The [honeycomb preprint](papers/honeycomb-boundary/honeycomb.pdf) separates exact representation from numerical approximation.
- **Theoretical physics:** What can a formal proof tell us about a physical theory? [Nested horizons](notes/horizons/README.md) pairs a speculative model with a [scaling obstruction](formal/horizons/NH001_Proof.lean). The calculus is testable independently of the hypothesis.
- **Astronomy and empirical science:** Could one more measurement change the conclusion? Compare the [Gaia timing correction](findings/astronomy.md#signed-scale) with [eight sensitivity tests](studies/README.md) across hydrology, mass spectrometry, ecology, and radio astronomy. The first changes the inputs. The second holds denominators fixed and computes exact stability radii.

## Latest additions

- [Propagating a quadratic character across zeros](findings/arithmetic.md#ward-zero-crossing)
- [Split-prime tests for four quartic covers](findings/arithmetic.md#quartic-split-digits)
- [A compact certificate for adaptive group testing](findings/testing.md#disjoint-tree-certificate)
- [The smallest shared two-state residual](findings/spectra.md#mirror-minimax-residual)
- [When an intertwiner survives a change of state](findings/spectra.md#common-mirror-commutant)
- [A reciprocal integral identifies a family of ray gaps](findings/spectra.md#strip-balance-rigidity)
- [Separating imbalance from packet averaging](findings/spectra.md#strip-defect-budget)
- [Two boundary values turn a defect profile into a reconstruction](findings/spectra.md#calibrated-metric-integrals)
- [An entire finite history can miss an escape cutoff](findings/spectra.md#finite-escape-control)
- [A positive finite pulse with zero integrated energy](findings/spectra.md#finite-mirror-cancellation)
- [The same Krylov weights can hide different recovery fidelities](findings/spectra.md#krylov-side-information)
- [When one frequency suffices for a two-packet decoder](findings/spectra.md#matched-mode-recovery)
- [A differential test for exact agreement of clocks](findings/spectra.md#exact-clock-fiber)
- [A logarithmic response escapes a finite rational span](findings/spectra.md#logarithmic-clock-obstruction)
- [A simple pole changes the leading finite-window error](findings/spectra.md#radial-window-order)
- [A resolution cost for a quadratic residual](findings/spectra.md#gaussian-gap-count)
- [Signed curl on the round Poincaré sphere](findings/spectra.md#closed-curl-quotient)
- [A tighter candidate budget for eight logical qubits](findings/spectra.md#erasure-storage-interval)
- [A proposed finite-size cost at high erasure rates](findings/spectra.md#erasure-finite-size)
- [Bell-test separation in a three-round erasure model](findings/spectra.md#bell-mask-certificate)
- [A proposed three-round exception to the peak-width rule](findings/spectra.md#erasure-peak-exception)
- [The placement of short bonds changes connectivity](findings/methods.md#ladder-contact-test)
- [An exact degeneracy defeats a low-band truncation](findings/spectra.md#triangle-degeneracy-test)
- [A necessary energy-window test for narrow bands](findings/spectra.md#spinor-window-screen)
- [A normal thermal load produces a cubic third harmonic](findings/spectra.md#electrothermal-harmonic-control)
- [A shared trace table for six quartic twists](findings/arithmetic.md#shared-quartic-trace-table)
- [A one-coefficient test for a dyadic character](findings/arithmetic.md#dyadic-character-cutoff)
- [Selecting one polynomial for many Witt-vector evaluations](findings/arithmetic.md#weighted-witt-selection)
- [A compression rule for one calibrated Fourier measurement](findings/methods.md#preserve-filtered-statistic)

## Browse by subject

| Subject | Records | Example |
| --- | ---: | --- |
| [Number theory and algebraic geometry](findings/arithmetic.md) | 29 | Eight rational points at 257 |
| [Probability and implicit functions](findings/sampling.md) | 6 | Which geometric counts can finite machines sample? |
| [Matchings and transfer matrices](findings/strips.md) | 14 | Boundary ranks for honeycomb matchings |
| [Discrete geometry, topology and repair](findings/lifting.md) | 16 | Simultaneous lifting of event records |
| [Adaptive queries and combinatorics](findings/testing.md) | 23 | An inclusive bound for adaptive group testing |
| [Spectra, inverse problems and physics](findings/spectra.md) | 65 | Can a projected information counter reproduce orbital clocks? |
| [Astronomy and measurement](findings/astronomy.md) | 21 | A lower bound from orbital geometry |
| [Algorithms, reusable methods and controls](findings/methods.md) | 17 | Keep reflected unknowns coupled |
| [Observations from four public datasets](findings/studies.md) | 10 | SWOT within 25 cm, full vs partial coverage |

To browse all nine scientific fields by permanent ID (`NPC-MATH`, `NPC-PHYS`, `NPC-ASTRO`, `NPC-CS`, `NPC-BIO`, `NPC-CHEM`, `NPC-EARTH`, `NPC-ENG`, `NPC-POLSCI`), open [DISCOVERIES.md](DISCOVERIES.md).

## Check this edition

[Verification guide](VERIFY.md) · [Earlier evidence by file](earlier.json) · [Edition manifest](EDITION.json) · [Scope and credits](SCOPE.md)

The v2026.12.16 edition has two RFC 3161 timestamp signatures. **393 files also have earlier evidence** in 51 selectively disclosed batches. The time bound applies to exact bytes and allows for the authorities’ stated accuracy. It leaves authorship, first discovery, scientific correctness and peer review open.

With Python 3.11 or newer and OpenSSL 3 on the path, review the verifier and its trust pins first. Then run in an isolated environment.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py
.venv/bin/python -B checks.py
```

[382 Lean source files](verification/builds.json) were compiled for the first edition. The larger [certificate collections](certificates/README.md) have separate replay requirements. Some papers extend beyond what has been checked in Lean. A pull request can cover a single intermediate step.

## Cite, reuse or correct a record

Cite the record ID, the [versioned archive](https://github.com/NickPlaysCrypto/gith-research/tree/v2026.12.16), and the underlying manuscript or credited proof. See [CITATION.cff](CITATION.cff). For corrections, [open an issue](https://github.com/NickPlaysCrypto/gith-research/issues/new) with the ID, disputed step and a checkable example. Avoid including private data.
