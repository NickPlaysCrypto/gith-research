# Ghost in the Harness · Research archive

**164 research records** · [NPC discovery index](DISCOVERIES.md) · [16 original manuscript PDFs](papers/README.md) · [59 original research notes](notes/INDEX.md) · [Lean sources](formal/) · [Public submissions](submissions.md)

This collection follows mathematical arguments from a first construction to the point where a reader can check them, find a missing assumption, or try the method elsewhere. It also records experiments that failed and observations worth testing on new data. The [machine-readable catalog](catalog.json) gives each record a stable ID and an evidence label.

## Start with a question

- **Why are the first five Fermat numbers prime?** [The divisor argument](notes/factor/REPORT.md) forces a gap in the possible powers of two. [Inspect the Lean proof](formal/additional/Descent.lean) and see why the argument stops at 641.
- **How much information has to cross a cut?** [Grid strips](findings/strips.md#parity) give a full-rank example. The [honeycomb preprint](papers/honeycomb-boundary/honeycomb.pdf) separates exact representation from numerical approximation.
- **Could one more measurement change the conclusion?** Compare the [Gaia timing correction](findings/astronomy.md#signed-scale) with [eight sensitivity tests](studies/README.md). The first changes the inputs. The second holds denominators fixed.
- **What can a formal proof tell us about a theory?** [Nested horizons](notes/horizons/README.md) pairs a speculative model with a [scaling obstruction](formal/horizons/NH001_Proof.lean). The calculus is testable independently of the hypothesis.

## Latest additions

- [When does a finite clock track a rotation?](findings/spectra.md#clock-return)
- [Inverting a periodic correction to a coordinate](findings/spectra.md#periodic-inverse)
- [A positive dilation keeps a line in one open half-plane](findings/spectra.md#dilated-line)
- [A mixed term survives superposition of two directional profiles](findings/spectra.md#two-center-mixing)
- [Which quantity stays fixed when layers couple?](findings/spectra.md#kagome-filling)
- [One positive triple with two through seven marked sites](findings/testing.md#single-triple-seven)
- [A mixed pair after four fresh triples](findings/testing.md#mixed-tests)
- [Nine marks on 27 sites need exactly 25 tests](findings/testing.md#nine-on-27)
- [A speed bound from incompatible boundary directions](findings/spectra.md#boundary-speed)
- [How many scalar readings identify an allocation?](findings/spectra.md#layer-count)
- [Registering boundary rays by depth](findings/spectra.md#two-sweeps)
- [The worst quadratic signal left after deleting readings](findings/spectra.md#robust-chord)
- [Redundant gap readings can erase a genuine transfer](findings/spectra.md#harmonic-gap)
- [A midpoint law forces a reciprocal potential](findings/spectra.md#shell-law)
- [A potential contrast detects an adjacent mass transfer](findings/spectra.md#shell-contrast)
- [When the lowest eigenspace cannot turn](findings/spectra.md#harmonic-ground)
- [Energy confines a two-channel orbit to an annulus](findings/spectra.md#binding-window)
- [Two squared mode frequencies recover a hidden rate](findings/spectra.md#two-mode-inverse)
- [Reusing a cancelled equation lowers the required degree](findings/spectra.md#orbit-degree)
- [Two circular rates can replace the fast peak](findings/spectra.md#missing-fast-mode)
- [A one-turn velocity test loses its apparent predictive advantage](findings/astronomy.md#gaia-turns)
- [A two-direction fit can still miss the velocity curve](findings/astronomy.md#gaia-rank)
- [Scheduling observations with independent zero points](findings/astronomy.md#interval-visits)
- [A frozen pulse phase recovers a known TESS system](findings/astronomy.md#tess-pulse)
- [Narrow radio span failed an incremental prediction test](findings/astronomy.md#radio-temporal)
- [A gigaparsec component was common in shuffled skies](findings/astronomy.md#absorber-connectivity)
- [A broad reference sweep has one sample near zero bias](findings/spectra.md#reference-grid)
- [Rescaling a spectrum and narrowing it are different tests](findings/spectra.md#scale-control)
- [Constant two-band energies leave the projector metric free](findings/spectra.md#projector-metric)
- [A full distribution of species counts from four draws](findings/studies.md#survey-distribution)
- [A strict proof check identified a redundant simplifier argument](findings/methods.md#lean-diagnostic)
- [Two directions identify phase but can lose handedness](findings/spectra.md#angular-readout)
- [Can a common dynamics generate five consistent shell readings?](findings/spectra.md#projection-hypothesis)

## Browse by subject

| Subject | Records | Example |
| --- | ---: | --- |
| [Number theory and algebraic geometry](findings/arithmetic.md) | 24 | Eight rational points at 257 |
| [Probability and implicit functions](findings/sampling.md) | 6 | Which geometric counts can finite machines sample? |
| [Matchings and transfer matrices](findings/strips.md) | 14 | Boundary ranks for honeycomb matchings |
| [Discrete geometry, topology and repair](findings/lifting.md) | 16 | Simultaneous lifting of event records |
| [Adaptive queries and combinatorics](findings/testing.md) | 22 | An inclusive bound for adaptive group testing |
| [Spectra, inverse problems and physics](findings/spectra.md) | 40 | Can a projected information counter reproduce orbital clocks? |
| [Astronomy and measurement](findings/astronomy.md) | 20 | A lower bound from orbital geometry |
| [Algorithms, reusable methods and controls](findings/methods.md) | 13 | Keep reflected unknowns coupled |
| [Observations from four public datasets](findings/studies.md) | 9 | SWOT within 25 cm, full vs partial coverage |

## Check this edition

[Verification guide](VERIFY.md) · [Earlier evidence by file](earlier.json) · [Edition manifest](EDITION.json) · [Scope and credits](SCOPE.md)

The v2026.12.14.3 edition has two RFC 3161 timestamp signatures. **383 files also have earlier evidence** in 42 selectively disclosed batches. The time bound applies to exact bytes and allows for the authorities’ stated accuracy. It leaves authorship, first discovery, scientific correctness and peer review open.

With Python 3.11 or newer and OpenSSL 3 on the path, review the verifier and its trust pins first. Then run in an isolated environment.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py
.venv/bin/python -B checks.py
```

[382 Lean source files](verification/builds.json) were compiled for the first edition. The larger [certificate collections](certificates/README.md) have separate replay requirements. Some papers extend beyond what has been checked in Lean. A pull request can cover a single intermediate step.

## Cite, reuse or correct a record

Cite the record ID, the [versioned archive](https://github.com/NickPlaysCrypto/gith-research/tree/v2026.12.14.3), and the underlying manuscript or credited proof. See [CITATION.cff](CITATION.cff). For corrections, [open an issue](https://github.com/NickPlaysCrypto/gith-research/issues/new) with the ID, disputed step and a checkable example. Avoid including private data.
