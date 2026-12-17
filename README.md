# Ghost in the Harness · Research archive

**230 research records** · [NPC discovery index](DISCOVERIES.md) · [16 original manuscript PDFs](papers/README.md) · [59 original research notes](notes/INDEX.md) · [Lean sources](formal/) · [Public submissions](submissions.md)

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

- [Which sparse odd weights escape every unit test?](findings/arithmetic.md#unit-sawtooth-support)
- [A uniform cutoff for detecting asymmetry](findings/arithmetic.md#unit-sawtooth-cutoff)
- [A binary lower bound on the support of a rational kernel](findings/methods.md#primitive-kernel-support)
- [Why matching theorem headers can miss a Lean assembly change](findings/methods.md#lean-elaboration-comparison)
- [From a quaternion frame to the closed Hodge curl operator](findings/spectra.md#intrinsic-curl-graph)
- [Recovering the domain of the curl square from weak tests](findings/spectra.md#weak-laplacian-domain)
- [Five is the smallest modulus that identifies every encoded left action](findings/spectra.md#unsigned-ranks-mod-five)
- [Two signed weights give an exact energy interval](findings/arithmetic.md#two-weight-energy-cone)
- [A discrete Maxwell spectrum allows continuously variable energy](findings/spectra.md#maxwell-fixed-helicity)
- [What a finite linear instrument can miss for all time](findings/spectra.md#maxwell-unseen-energy)
- [Exactly 23 complex channels recover the first five signed frequencies](findings/spectra.md#maxwell-first-band-readout)
- [Four snapshots suffice with 23 complex channels on the first band](findings/spectra.md#maxwell-four-snapshots)
- [Thirty ideal threshold values recover the Klein coefficients](findings/spectra.md#klein-threshold-readout)
- [A six-value distribution for the difference of observation thresholds](findings/spectra.md#threshold-bias-blocks)
- [Exact time filters on an even frequency lattice](findings/spectra.md#even-frequency-time-filter)
- [An exact scalar optimum in a fermion correlation bound](findings/arithmetic.md#cayley-scalar-optimum)
- [A proposed sharp interval for fermionic logarithmic negativity](findings/spectra.md#fermion-cross-block-interval)
- [A proposed contraction formula for a biased qubit bath](findings/spectra.md#biased-damping-coefficient)
- [An off-axis tangent beats every axial test](findings/spectra.md#axis-restriction-fails)
- [Remembering erasure flags changes local contraction](findings/spectra.md#flagged-mode-information)
- [A passive three-round memory needs between 11 and 13 carriers under proposed bounds](findings/spectra.md#passive-erasure-width)
- [A network signature can outlive a whole-cell comparison](findings/spectra.md#kagome-coordinate-screen)
- [A rigid reference shift still leaves seven pilot spectra outside the target window](findings/spectra.md#rigid-band-window)
- [An odd filling flags a gap claim for a second look](findings/spectra.md#odd-filling-screen)
- [A shorter Rh–Ge contact than Rh–Rh in an ordered rhombohedral model](findings/spectra.md#rh-ge-neighbor-shells)
- [Two transverse-response shapes agree through cubic order](findings/spectra.md#nernst-cubic-degeneracy)
- [Two thicknesses test a common-scale transport explanation](findings/spectra.md#sheet-determinant-control)
- [Identical bond marginals can give three different spanning probabilities](findings/methods.md#correlated-path-control)

## Browse by subject

| Subject | Records | Example |
| --- | ---: | --- |
| [Number theory and algebraic geometry](findings/arithmetic.md) | 33 | Eight rational points at 257 |
| [Probability and implicit functions](findings/sampling.md) | 6 | Which geometric counts can finite machines sample? |
| [Matchings and transfer matrices](findings/strips.md) | 14 | Boundary ranks for honeycomb matchings |
| [Discrete geometry, topology and repair](findings/lifting.md) | 16 | Simultaneous lifting of event records |
| [Adaptive queries and combinatorics](findings/testing.md) | 23 | An inclusive bound for adaptive group testing |
| [Spectra, inverse problems and physics](findings/spectra.md) | 87 | Can a projected information counter reproduce orbital clocks? |
| [Astronomy and measurement](findings/astronomy.md) | 21 | A lower bound from orbital geometry |
| [Algorithms, reusable methods and controls](findings/methods.md) | 20 | Keep reflected unknowns coupled |
| [Observations from four public datasets](findings/studies.md) | 10 | SWOT within 25 cm, full vs partial coverage |

To browse all nine scientific fields by permanent ID (`NPC-MATH`, `NPC-PHYS`, `NPC-ASTRO`, `NPC-CS`, `NPC-BIO`, `NPC-CHEM`, `NPC-EARTH`, `NPC-ENG`, `NPC-POLSCI`), open [DISCOVERIES.md](DISCOVERIES.md).

## Check this edition

[Verification guide](VERIFY.md) · [Earlier evidence by file](earlier.json) · [Edition manifest](EDITION.json) · [Scope and credits](SCOPE.md)

The v2026.12.17 edition has two RFC 3161 timestamp signatures. **394 files also have earlier evidence** in 52 selectively disclosed batches. The time bound applies to exact bytes and allows for the authorities’ stated accuracy. It leaves authorship, first discovery, scientific correctness and peer review open.

With Python 3.11 or newer and OpenSSL 3 on the path, review the verifier and its trust pins first. Then run in an isolated environment.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py
.venv/bin/python -B checks.py
```

[382 Lean source files](verification/builds.json) were compiled for the first edition. The larger [certificate collections](certificates/README.md) have separate replay requirements. Some papers extend beyond what has been checked in Lean. A pull request can cover a single intermediate step.

## Cite, reuse or correct a record

Cite the record ID, the [versioned archive](https://github.com/NickPlaysCrypto/gith-research/tree/v2026.12.17), and the underlying manuscript or credited proof. See [CITATION.cff](CITATION.cff). For corrections, [open an issue](https://github.com/NickPlaysCrypto/gith-research/issues/new) with the ID, disputed step and a checkable example. Avoid including private data.
