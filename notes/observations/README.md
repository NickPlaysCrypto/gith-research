# What can a blended spectrum actually tell us?

**Research decision · Astro Hunter · 13 December 2026**

The highest-value next experiment is to **predict the relative motion of two unresolved line systems on epochs where ordinary single-velocity measurements may be misleading**. Use a second spectral measurement to test the explanation. Require the method to say when the motion is unidentifiable. Use the orbit work to choose observations that can reveal that failure.

A five-seat AI review of the earlier study at `9e28b1b` generated this direction. The seats worked in separate contexts using the same model family. This was an internal adversarial exercise, without independent human referees, a cross-vendor Physics Lab P7 ballot or any publication decision. The original studies, production gates and withheld external data remain untouched.

| Perspective | Most consequential objection | What changed |
|---|---|---|
| Binary-star observer | The strongest velocity witnesses include unusual line profiles. | Replayed every source against the original transit IDs and split. Split the targets by scientific question. |
| Geometry | Freeing one common angle and freeing every epoch have dramatically different costs. | Derived an exact criterion for whole amplitude families and proved the algebra in Lean. |
| Experimental design | Feedback changes how many observations an observer must consume. | Derived a conditional five-visit strategy and exhaustively checked its small cases. |
| Spectroscopy | A single pulsating disk can reproduce several proposed blend diagnostics exactly. | Constructed a counterexample and a stronger two-frequency test with a sharp identifiability boundary. |
| Field-impact editor | Sampling only opposite extremes can erase the width signal. A good conventional schedule may already suffice. | Tested four schedules at identical costs. A strong baseline wins one of the stress tests. |

## What changed in the data

All numbers below are exploratory. We reused 399 previously selected systems, with no new telescope data. The original orbital solutions, hard allowances, chronological splits and visit boundaries were held fixed. [ESA's epoch definitions](https://gea.esac.esa.int/archive/documentation/GDR4/Gaia_archive/chap_datamodel/sec_dm_spectroscopy/ssec_dm_rvs_epoch_parameters_single.html) distinguish velocity validity, outliers in other spectral quantities, deblending and validity of the fitted broadening parameter. All eight original witness transits have astrometric-motion correction bit 54 set. They cannot serve as an independent instrument.

| Minimum required velocity semi-amplitude, km/s | 16124544179946112 early / late | 20478992478455936 early / late |
|---|---:|---:|
| Conservative catalog ceiling | 18.81 | 13.95 |
| Previous selection, also unchanged by excluding only RV outliers | 19.152 / 19.649 | 14.126 / 15.904 |
| Require outlier status 0 and neither reblended nor deblended | 6.179 / 13.558 | 14.126 / 15.265 |
| Additionally require valid broadening | 6.179 / 13.558 | 14.126 / 13.914 |

- **16124544179946112 is the better line-shape experiment.** Its two positive extremes have statuses 8 and 2, respectively a low cross-correlation peak and outlying broadening. Both velocities are valid. Removing those data can remove real signal. Even after the strictest cut, the rank association of fitted broadening with absolute catalog orbital velocity is 0.815 on 16 visits, 0.829 after partialling out expected signal-to-noise by ranks, and at least 0.775 after deleting any one visit. Eight of 110 selected sources with at least ten qualifying visits score as high, including this one. Phase-dependent blending, instrumental response and astrophysical variability remain live rivals.
- **20478992478455936 is the better amplitude stress test.** The original late minimum used a reblended transit. A replacement pair survives the profile cut. The strictest cut drops the late floor just below the conservative cap, although the full-series floor remains 15.250. A published [DR3 LAMOST warning](https://arxiv.org/pdf/2608.06453#page=33) makes this an especially useful control. Prioritizing a discrepancy is different from claiming a new object.

The profile and broadening masks leave enough points for a pair in each split on 397 and 149 systems, respectively. They are post hoc sensitivity checks that change sampling. No new discovery count follows. Inputs, flags and full results · replay.

## The main bet

At two Fourier frequencies k and 2k, compare two disjoint groups of lines. Each group sees a different mixture of the same moving components. Under fixed translated profiles and a common instrumental response, ratios remove the common shift and blur. **Five distinct relative phases determine their differences up to sign and wrapping. Four can fail.** The first five alone cannot validate the model. Predict a withheld harmonic on the next visit and compare the inferred motion to independent, resolved measurements.

[Derivation and edge cases](SPECTRA.md) · Lean source · kernel receipt · [observing geometry](OBSERVING.md).

The field has strong alternatives. [Hadrava](https://arxiv.org/abs/0909.0172) develops Fourier disentangling. [Santerne et al.](https://arxiv.org/abs/1505.02663) use mask dependence, width and asymmetry for blends. [FIESTA](https://academic.oup.com/mnras/article/491/3/4131/5637892) uses Fourier information to study stellar variability. [MESS](https://arxiv.org/abs/2602.05610) jointly fits two spectral templates across visits. The opportunity is a small, auditable test of when relative motion is identifiable despite uncalibrated common shifts, plus a measured gain in difficult cases. The literature search did not establish priority for that combination.

### What could kill the idea

In 3,600 synthetic draws, five visits set the map and three additional first-harmonic measurements were used for recovery without fitting their second harmonics. With line-area fractions 0.18 and 0.67 and coefficient noise SD 0.001 per real and imaginary part, reducing the sampled relative phase half-span from 2.6 to 0.2 radians raised the median worst phase error from **0.274° to 29.56°**. The median maximum withheld prediction residual actually fell from 0.0080 to 0.0044 in projective distance. A small residual can coexist with unusable motion estimates. Require a conditioning check and an independent error benchmark.

The paired schedule experiment used five of 15 candidate dates, three common test dates, 300 draws per row and the same measurement realizations for every policy. Count trials with worst error below 5° on the three test phases relative to the first test phase, allowing one global component exchange. This threshold is a simulation diagnostic. It has no calibrated physical interpretation.

| Synthetic conditions | Maximize RV information | Even orbital spacing | Maximize phase spread¹ | Protect against angle error¹ |
|---|---:|---:|---:|---:|
| Distinct masks, correct prediction | 15 | 300 | 300 | 300 |
| Distinct masks, angle error up to 0.5 radians | 108 | 298 | 291 | 300 |
| Same error, amplitude 0.7 instead of planned 2.6 | 30 | **105** | 84 | 52 |
| Same error, similar mask weights 0.36 and 0.39 | 35 | 224 | 173 | **259** |

¹ Use the Vandermonde volume of the predicted complex phases. The last column maximizes the worst volume at 41 sampled offsets. It has no continuum guarantee. Both policies assume a 2.6-radian amplitude. Even orbital spacing is a strong default when the amplitude forecast is poor. These controlled examples exclude line masks cut out of real pixels, correlated detector errors and weather.

## A reusable way to search for extensions

The common problem is **identifiability under nuisance transformations**. First construct two explanations that look identical to the instrument. Then ask for the least expensive new measurement that breaks exactly that ambiguity. Check how small the difference can become again under noise, dropped visits and calibration drift. Use the answer to decide whether a new observable is worth developing.

| Information lost | Mathematical operation | What remains ambiguous | Measurement that can resolve it |
|---|---|---|---|
| Unknown velocity zero point | Take pair differences, or project out an instrument intercept | Curves differing by a constant | Stable absolute reference |
| Unknown orbital orientation | Minimize the retained directional range over the unit circle | Directions compressed by poor cadence | A visit across the narrowest projection |
| Unknown broadening shared across masks | Difference cumulants | A pulsating disk can match through third order | Fourth cumulant or independently measured line-spread function |
| Unknown common spectral shift and blur | Take projective coordinates at each frequency | A fractional linear change of the hidden phase | Couple the fundamental and its second harmonic |
| Arbitrary common motion | Infer relative displacement | Stationary contaminant versus a bound binary | Independent calibration plus spatial association |

Three other fields suggest tests. **Error-correcting codes** explain why q faults per rival cost 2q potential disagreements. **Inverse spectral theory** motivates comparing the same physical system under different labelled probes. In the lab's H1 inverse-spectral work, mixed fourth traces expose couplings that individual traces hide. The mask calculation also uses differential information, with its own distinct proof. **Experimental design** separates algebraic uniqueness from stable inference. A tiny least singular value can make an identifiable model useless. Search next for measurement pairs whose combined symmetries leave only physically acceptable ambiguities.

## How to find the direction with the greatest impact

Spend the next unit of effort on the cheapest observation that could reverse the ranking. Keep discoveries, estimator accuracy, observing efficiency and mathematical priority separate.

| Rank | Research question | First test, then stop or promote |
|---|---|---|
| 1 | Can we recover motion from unresolved blends, or identify when recovery is unsafe? | Demonstrate mask invariance and conditioning on real single-star spectra with injected secondary lines. Stop the velocity claim if the same masks fail under instrument changes or a two-template fit dominates at equal coverage. Retain a falsification diagnostic if it catches bad confident fits. |
| 2 | Can we expose the cost of the wrong phase model before observing? | Refit correlated ephemerides and aliases, then replay identical date menus with weather and instrument offsets. Promote only if more correct, decisive results per allocated hour survive a comparison with uniform, information-based and adaptive policies. |
| 3 | Is a named Gaia discrepancy physical? | On the 68-day target predict profile change at fixed orbital phases. On the 588-day target predict a repeatable amplitude excess. Use independent wavelength calibration, spectra and source association. If the effect follows instrument or aperture, report that mechanism. |
| 4 | Can these tests revise population estimates? | Defer until a denominator, selection function, contamination model and adjudicated controls exist. Two hand-picked cases cannot answer this question. |

### A concrete experiment with a decision at each stage

1. **Inventory, then freeze.** Build a metadata-only census of [APOGEE visit spectra](https://www.sdss4.org/dr17/irspec/spectra/) and [known double-lined systems](https://arxiv.org/abs/2107.10860). Count usable distinct visits, masks and independent reference labels before opening held-out spectra. Exclude all development systems. Use physical-system splits, group instruments and nights, and reserve distinctly resolved epochs or independent spectra for truth. A label derived from the test pixels cannot be its own validation. The [Caltech TRES/FEROS release](https://data.caltech.edu/records/0jxb3-ny611) is an alternative development set with separate zero points.
2. **Try to break the extraction.** Inject controlled shifts, varying line-spread functions, continuum errors, masks with clipped wings, changing flux ratios, activity, pulsators, triples and stationary contaminants. Freeze the velocity coordinate, windows, normalization, frequencies, alias limits, mask separation, singular-value threshold, abstention rule and cost of a wrong answer. Include an identical-mask control. Test whether changing the spectrograph alone creates a convincing signal.
3. **Blind comparison.** On identical visits compare the two-frequency test, full-profile disentangling and a MESS-style fit. Include each with and without the new scheduling rule. Primary outcome is independently correct relative-velocity excursions per 100 assigned systems within a tolerance calibrated and fixed on controls. Score errors, abstentions, missing labels, interpolation failures and telescope minutes separately. Keep phase recovery as a secondary endpoint when unwrapping cannot be certified. Require new harmonic predictions and independent velocities. Use a separate instrument or spatial association to resolve the stationary-contaminant ambiguity.
4. **Decide before scaling.** Subject to instrument costs, require a point gain of at least five additional correct systems per 100, a positive paired lower confidence bound and an upper bound below one additional wrong system per 100. Freeze the strongest comparator on development data. Block resampling or randomization by source and shared observing conditions. Report worst-case bounds for missing references. Even zero adverse events in 40 independent systems leaves an 8.81% one-sided 97.5% upper bound. To go below 1% with zero events takes 368 independent trials at that level. A small pilot can eliminate a bad idea, but cannot certify that guardrail.
5. **Build only what wins.** If recovery works, target the low-separation regime and release a reproducible test per source. If scheduling alone works, supply an observing table listing the adopted rival families, budget, margin and counterexample for declined cases. A possible downstream comparison is [GAMS](https://arxiv.org/abs/2612.15890). No collaboration or data access is assumed. If neither wins, the exact counterexamples still delimit what existing catalog fields can settle.

## Replay and evidence

From the Astro Hunter root, the numerical Gaia run uses the original pinned files under `state/gaia-validation`, `state/gaia-design` and `state/gaia-budget`. The synthetic checks use NumPy. The local run used NumPy 2.5.5, SciPy 1.18.1 and PyArrow 26.0.1.


The audit concatenates [the pinned observation model](../../formal/astrometry/Budget.lean) with the new source. H1 checked **seven new declarations** and seven inherited ones. The observational interpretation, orbit conversion, trigonometric optima, adaptive proof, profile formation, numerical interpolation and archival replay remain outside Lean. The empirical results concern the existing Gaia archive and synthetic data. No independent spectra were examined. Data credit goes to ESA Gaia and DPAC.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
