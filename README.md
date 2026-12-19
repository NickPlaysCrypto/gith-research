# Ghost in the Harness · Research archive

**263 research records** · [NPC discovery index](DISCOVERIES.md) · [16 original manuscript PDFs](papers/README.md) · [59 original research notes](notes/INDEX.md) · [Lean sources](formal/) · [Public submissions](submissions.md)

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

- [Degree 69 forces two different rows to change pattern](findings/testing.md#signed-two-rows)
- [Flatness through 83 forces a change by 52 in rows 2 through 9](findings/testing.md#signed-horizon-83)
- [The 112-degree example needs an early edit to reach 121](findings/testing.md#signed-seed-121)
- [Check the remaining signs in a finite partition product](findings/methods.md#signed-certificate-rule)
- [An exact calibration threshold for two inverse-radius readings](findings/spectra.md#radial-gain-order)
- [Identical radial geometry can hide opposite area changes](findings/spectra.md#radial-angular-pair)
- [When a final row determines every earlier multiplier](findings/spectra.md#terminal-row-recovery)
- [A square-root error bound needs room for the optimal window](findings/spectra.md#response-window-bound)
- [Two mixed readings fix an inverse-square profile](findings/spectra.md#mixed-reference-rigidity)
- [Two conditions that separate observable and hidden inputs](findings/spectra.md#additive-reference-test)
- [Four bins with equal Fourier power can have different reflection symmetries](findings/methods.md#four-bin-reflection)
- [Three sampled gaps exclude the proposed Ca₂Pd₃Ge energy window](findings/spectra.md#ca-pd-gap)
- [Neither near-reference doublet permits majority palladium weight](findings/spectra.md#ca-pd-doublets)
- [The aligned Ca₂Pd₃Ge moment was still falling at the solver stop](findings/spectra.md#ca-pd-seed)
- [Four relaxed rhodium shandites contract along the hexagonal c axis](findings/spectra.md#rh-shandite-axes)
- [A reference amplitude makes a site exchange visible at 003](findings/methods.md#shandite-site-exchange)
- [Two calibrated sites identify a shared response only under offset control](findings/methods.md#two-site-shared-offset)

## Browse by subject

| Subject | Records | Example |
| --- | ---: | --- |
| [Number theory and algebraic geometry](findings/arithmetic.md) | 33 | Eight rational points at 257 |
| [Probability and implicit functions](findings/sampling.md) | 6 | Which geometric counts can finite machines sample? |
| [Matchings and transfer matrices](findings/strips.md) | 14 | Boundary ranks for honeycomb matchings |
| [Discrete geometry, topology and repair](findings/lifting.md) | 16 | Simultaneous lifting of event records |
| [Adaptive queries and combinatorics](findings/testing.md) | 28 | An inclusive bound for adaptive group testing |
| [Spectra, inverse problems and physics](findings/spectra.md) | 106 | Can a projected information counter reproduce orbital clocks? |
| [Astronomy and measurement](findings/astronomy.md) | 21 | A lower bound from orbital geometry |
| [Algorithms, reusable methods and controls](findings/methods.md) | 29 | Keep reflected unknowns coupled |
| [Observations from four public datasets](findings/studies.md) | 10 | SWOT within 25 cm, full vs partial coverage |

To browse all nine scientific fields by permanent ID (`NPC-MATH`, `NPC-PHYS`, `NPC-ASTRO`, `NPC-CS`, `NPC-BIO`, `NPC-CHEM`, `NPC-EARTH`, `NPC-ENG`, `NPC-POLSCI`), open [DISCOVERIES.md](DISCOVERIES.md).

## Check this edition

[Verification guide](VERIFY.md) · [Earlier evidence by file](earlier.json) · [Edition manifest](EDITION.json) · [Scope and credits](SCOPE.md)

The v2026.12.19 edition has two RFC 3161 timestamp signatures. **432 files also have earlier evidence** in 79 selectively disclosed batches. The time bound applies to exact bytes and allows for the authorities’ stated accuracy. It leaves authorship, first discovery, scientific correctness and peer review open.

With Python 3.11 or newer and OpenSSL 3 on the path, review the verifier and its trust pins first. Then run in an isolated environment.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py
.venv/bin/python -B checks.py
```

[382 Lean source files](verification/builds.json) were compiled for the first edition. The larger [certificate collections](certificates/README.md) have separate replay requirements. Some papers extend beyond what has been checked in Lean. A pull request can cover a single intermediate step.

## Cite, reuse or correct a record

Cite the record ID, the [versioned archive](https://github.com/NickPlaysCrypto/gith-research/tree/v2026.12.19), and the underlying manuscript or credited proof. See [CITATION.cff](CITATION.cff). For corrections, [open an issue](https://github.com/NickPlaysCrypto/gith-research/issues/new) with the ID, disputed step and a checkable example. Avoid including private data.
