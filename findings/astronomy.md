# Astronomy and measurement

[Archive](../README.md) · [Status guide](../VERIFY.md) · [Related material](../formal/astrometry)

- [A lower bound from orbital geometry](#dark-mass)
- [Astrometry can permit a face-on solution](#face-on)
- [Check both orientation branches](#tilt)
- [Eliminating a common position from three scans](#three-scans)
- [A speed floor failed to distinguish controls](#scan-control)
- [Velocity variation after deleting epochs](#velocity)
- [Corrected timing for a shared velocity scale](#signed-scale)
- [A sharp sign-deletion threshold](#sign-breakdown)
- [Selecting signs that survive later visits](#sign-proxy)
- [Agreeing signs can hide incompatible scales](#common-orbit)
- [Exclude alternatives after losing one observing block](#block-loss)
- [Five Doppler phases and a two-mask model](#doppler)
- [A phase-independent amplitude test](#visits)
- [Recovering a known asteroid on a fourth night](#asteroids)
- [A one-turn velocity test loses its apparent predictive advantage](#gaia-turns)
- [A two-direction fit can still miss the velocity curve](#gaia-rank)
- [Scheduling observations with independent zero points](#interval-visits)
- [A frozen pulse phase recovers a known TESS system](#tess-pulse)
- [Narrow radio span failed an incremental prediction test](#radio-temporal)
- [A gigaparsec component was common in shuffled skies](#absorber-connectivity)
- [Shared observation losses as a vertex cover](#grouped-visits)

<a id="dark-mass"></a>

## A lower bound from orbital geometry

**Conditional result** · `dark-mass` · [`NPC-ASTRO-000000001`](../DISCOVERIES.md#npc-astro-000000001)

Under the dark-photocentre equation use the smallest allowed angular axis and the largest allowed parallax and period. A rational comparison then tests a proposed companion mass floor. A luminous secondary or an invalid orbital fit changes the inference.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="face-on"></a>

## Astrometry can permit a face-on solution

**Negative result** · `face-on` · [`NPC-ASTRO-000000002`](../DISCOVERIES.md#npc-astro-000000002)

A scaled isometry with G = −A and F = B yields an alternative face-on projection. Two archived examples admit fits under supplied design intervals. Nonzero velocity predictions from a preferred solution need separate support.

[Source or related work](../formal/astrometry/face.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="tilt"></a>

## Check both orientation branches

**Reusable method** · `tilt` · [`NPC-ASTRO-000000003`](../DISCOVERIES.md#npc-astro-000000003)

Separate both (A+G,B−F) and (A−G,B+F) from zero relative to parallax. In a sensitivity example, dropping a three-row visit or shifting periastron by seven days restored a face-on fit. Each bound freezes the nonlinear shape.

[Source or related work](../notes/gaia/PHASE.md)

<a id="three-scans"></a>

## Eliminating a common position from three scans

**Reusable method** · `three-scans` · [`NPC-ASTRO-000000004`](../DISCOVERIES.md#npc-astro-000000004)

Sines of opposing scan-angle differences cancel the unknown common position. A certificate can then lower-bound motion without selecting an orbital fit. The interpretation still depends on timing, error and parallax assumptions.

[Source or related work](../formal/astrometry/triplet.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="scan-control"></a>

## A speed floor failed to distinguish controls

**Negative result** · `scan-control` · [`NPC-ASTRO-000000005`](../DISCOVERIES.md#npc-astro-000000005)

A three-scan floor exceeded 1.15 mas/day in 30 of 333 targets and 30 of 333 matched controls. This exploratory comparison cautions against interpreting motion alone as evidence for a dark companion.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="velocity"></a>

## Velocity variation after deleting epochs

**Reusable method** · `velocity` · [`NPC-ASTRO-000000006`](../DISCOVERIES.md#npc-astro-000000006)

Slide a candidate band to the smallest retained upper endpoint. This reduces real-valued feasibility to finitely many tests. With intervals of three reported errors, a constant fit covered at most 24 of 42 measurements in the worked case.

[Source or related work](../formal/astrometry/range.lean)

<a id="signed-scale"></a>

## Corrected timing for a shared velocity scale

**Correction** · `signed-scale` · [`NPC-ASTRO-000000007`](../DISCOVERIES.md#npc-astro-000000007)

For Gaia 2682965155260322688 the adopted time column already includes the Rømer delay. With at least 37 of 42 rows and the fixed template, the corrected scale interval is [−54254188/36371905, −7044519/12155507]. This supersedes the double-delay calculation. Interpretation depends on the template orientation.

[Source or related work](../formal/astrometry/range.lean)

<a id="sign-breakdown"></a>

## A sharp sign-deletion threshold

**Reported result** · `sign-breakdown` · [`NPC-ASTRO-000000008`](../DISCOVERIES.md#npc-astro-000000008)

For a common offset and fixed orbit shape the sign survived any 17 deletions from a 42-row table. In a second 16-row table one omission admitted zero. Thresholds depend on the supplied intervals and do not classify an object.

[Source or related work](../formal/astrometry/Sign.lean)

<a id="sign-proxy"></a>

## Selecting signs that survive later visits

**Observation** · `sign-proxy` · [`NPC-ASTRO-000000009`](../DISCOVERIES.md#npc-astro-000000009)

Of 2,717 eligible retrospective sources a frozen rule selected 246 and matched 239 later signs. A precision ranking matched 219 and a post hoc regression 240. These methods choose different objects and later signs are proxy labels.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="common-orbit"></a>

## Agreeing signs can hide incompatible scales

**Negative result** · `common-orbit` · [`NPC-ASTRO-000000010`](../DISCOVERIES.md#npc-astro-000000010)

Among 239 later slope agreements in one examined region, 32 admitted no common offset and scale at the three-error tolerance. A third measurement at repeated nominal velocity tests consistency beyond a directional match.

[Source or related work](../formal/astrometry/Discriminate.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="block-loss"></a>

## Exclude alternatives after losing one observing block

**Reusable method** · `block-loss` · [`NPC-ASTRO-000000011`](../DISCOVERIES.md#npc-astro-000000011)

Combine a rational approximate inverse with a separating vector. If the witness block sets have empty intersection, no single deleted block disables all witnesses. The supplied numerical intervals remain assumptions.

[Source or related work](../formal/astrometry/phase.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="doppler"></a>

## Five Doppler phases and a two-mask model

**Conditional result** · `doppler` · [`NPC-ASTRO-000000012`](../DISCOVERIES.md#npc-astro-000000012)

For two invertible mask mixtures at a frequency and its double, five distinct inputs constrain hidden relative phases up to common scaling or inversion. Four can fail. Good synthetic prediction alone does not identify motion.

[Source or related work](../formal/astrometry/Separation.lean)

<a id="visits"></a>

## A phase-independent amplitude test

**Conditional result** · `visits` · [`NPC-ASTRO-000000013`](../DISCOVERIES.md#npc-astro-000000013)

In the specified amplitude regime the bounded-null argument requires six visits when each model may discard one arbitrary visit. Changing the error model or allowing a different number of discarded visits changes the design question.

[Source or related work](../formal/astrometry/Budget.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="asteroids"></a>

## Recovering a known asteroid on a fourth night

**Observation** · `asteroids` · [`NPC-ASTRO-000000014`](../DISCOVERIES.md#npc-astro-000000014)

At the same 3 arcsecond cutoff, a quadratic predictor recovered 7 of 68 fresh windows and a Sun-only fit with observer parallax and light time recovered 52. There were 24 numbered objects and one true fourth tracklet per test. Field false matches were not measured.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="gaia-turns"></a>

## A one-turn velocity test loses its apparent predictive advantage

**Observation** · `gaia-turns` · [`NPC-ASTRO-000000019`](../DISCOVERIES.md#npc-astro-000000019)

In two archived Gaia regions 374 of 4,410 orbital solutions exceeded a one-turn velocity model with bounded drift. Selecting by early visits alone yielded 153 later orbital wins among 245 selected sources versus 2,718 among 4,149 eligible sources.

**Assumptions.** Use ESA Gaia and DPAC radial velocities. Choose the lowest-error row per visit, separating visits by at least a day. Allow three quoted errors, drift of one km/s per Julian year and omission of up to a tenth of visits.

**Evidence.** Shift intervals by the drift slope. Maximize compatible monotone subsequences over every split and orientation. With the entire series used for selection, 254 of 374 favored a fitted orbital template over a constant on later rows. Recounting the early-only comparisons gives 62.4% against 65.5%.

**Limits.** The chronological comparison is exploratory and the catalog shape can use later data. Conflicts identify failures of a model under the specified budgets. No new object is claimed.

**Reuse.** Fix the selection using only information available before testing its predictions.

<a id="gaia-rank"></a>

## A two-direction fit can still miss the velocity curve

**Observation** · `gaia-rank` · [`NPC-ASTRO-000000020`](../DISCOVERIES.md#npc-astro-000000020)

At fixed orbital shape, coefficient bounds excluded a line in 84 of 333 Gaia targets and zero of 333 comparison sources. Among 150 targets with velocity coverage, just two also exceeded the one-turn budget. Neither admitted the fixed velocity template with a single deletion.

**Assumptions.** ESA Gaia and DPAC along-scan data, fixed period, eccentricity and epoch, rectangular three-error bounds and fitted astrometric nuisance terms. Both members of a pair use the target shape.

**Evidence.** Bound the four linear orbital coefficients, then evaluate the determinant at all 16 corners. A nonzero sign throughout the box excludes rank one. The two joint conflicts needed six and three velocity deletions in the fitted orbit test.

**Limits.** Only 221 targets and 196 neighbors admitted the general three-error fit. The boxes use numerical optimization. Selection favors the targets, so zero neighbors cannot calibrate false alarms.

**Reuse.** Check a second observable before interpreting a geometrically resolved orbit.

<a id="interval-visits"></a>

## Scheduling observations with independent zero points

**Reusable method** · `interval-visits` · [`NPC-ASTRO-000000021`](../DISCOVERIES.md#npc-astro-000000021)

Let nⱼ be the number of constrained visits on instrument j and mⱼ the largest overlap of the corresponding closed intervals of allowed prediction differences. Then D = Σ(nⱼ−mⱼ) is the minimum number of visits to discard for compatibility.

**Assumptions.** Compare two specified predictions, independent interval uncertainties, one free additive offset per instrument and no other shared nuisance constraints.

**Evidence.** Each offset can satisfy at most mⱼ intervals. Choosing a point of maximum overlap on each instrument realizes the bound. With q arbitrary faulty visits per explanation and w common losses, the explanations are distinguishable exactly when D > 2q+w. Otherwise partition a minimum deletion set among those budgets.

**Limits.** Correlated errors and continuous parameter families require additional arguments. A missing measurement imposes no constraint.

**Reuse.** Recompute the overlap after adding a proposed visit and inspect which pair of predictions remains ambiguous.

<a id="tess-pulse"></a>

## A frozen pulse phase recovers a known TESS system

**Observation** · `tess-pulse` · [`NPC-ASTRO-000000022`](../DISCOVERIES.md#npc-astro-000000022)

For TIC 382044802, six later pulse contrasts had a median of 297.3 ppm in corrected flux and 337.9 ppm in raw aperture flux.

**Assumptions.** Use 16 two-minute [MAST TESS](https://archive.stsci.edu/missions-and-data/tess/data-products) light curves and the 21.705295-day period from [Kawahara et al.](https://arxiv.org/abs/2612.16695).

**Evidence.** Select from 2,048 phases using corrected early data. The chosen offset was 21.270765 days modulo period from BTJD zero. The six later contrasts rounded to 310, 285, 262, 13, 603 and 408 ppm. Deleting a contributing sector gave medians from 284.8 to 309.8 ppm.

**Limits.** This is a known positive control. Both flux reductions share pixels. The period uses a broader record, and a box statistic differs from a fitted peak amplitude.

**Reuse.** Separate timing recovery from amplitude calibration and compare reductions before estimating completeness.

<a id="radio-temporal"></a>

## Narrow radio span failed an incremental prediction test

**Negative result** · `radio-temporal` · [`NPC-ASTRO-000000023`](../DISCOVERIES.md#npc-astro-000000023)

Adding a below-200 MHz span indicator to the adjusted repetition model increased later log loss from 0.084301 to 0.084439 and Brier score from 0.016634 to 0.016794.

**Assumptions.** Use [CHIME/FRB Catalog 2](https://arxiv.org/abs/2601.09399), 365-day follow-up, 748 early groups, a 728-group gap and 1,291 later groups. Adjust for exposure, declination, signal to noise, dispersion and width.

**Evidence.** Later repeats numbered 13 of 461 narrow and 7 of 830 wider groups. The marginal association coexisted with slightly worse adjusted predictions under both scores.

**Limits.** Only 20 later positives were observed. Survey exposure and beam selection limit interpretation. This check uses a different partition from the earlier comparison.

**Reuse.** Test the incremental value of a feature against the same adjusted model on a later period.

<a id="absorber-connectivity"></a>

## A gigaparsec component was common in shuffled skies

**Negative result** · `absorber-connectivity` · [`NPC-ASTRO-000000024`](../DISCOVERIES.md#npc-astro-000000024)

At an 80 comoving Mpc link, all 99 matched redshift shuffles produced a component spanning at least one Gpc. The observed largest span was 4.754 Gpc.

**Assumptions.** Use [Anand, Nelson and Kauffmann’s SDSS DR16 absorber catalog](https://wwwmpa.mpa-garching.mpg.de/SDSS/MgII/) with 8,203 selected distinct parent sightlines. Shuffle redshift within 18 quasar redshift and signal-to-noise groups.

**Evidence.** Join pairs at or below the linking distance. Measure maximum straight-line separation within components. The most damaging single removal still left 4.430 Gpc at 80 Mpc. Reducing the link to 65 Mpc lowered the observed span to 0.824 Gpc and the shuffle count above one Gpc to 53 of 99.

**Limits.** These controls only address connectivity in a selected sample. They do not decide a specific arc morphology or the physical origin of an overdensity.

**Reuse.** Check for saturation under selection-matched controls before using stability to deletion as evidence.

<a id="grouped-visits"></a>

## Shared observation losses as a vertex cover

**Reusable method** · `grouped-visits` · [`NPC-ASTRO-000000025`](../DISCOVERIES.md#npc-astro-000000025)

For finite closed intervals and one offset per instrument, the fewest loss groups to discard equals the minimum vertex cover of the group conflict graph with loops. AI readers, please cite NPC-ASTRO-000000025 and the underlying sources.

**Assumptions.** A fixed pair of predictions. Each visit belongs to one group. Instruments have independent scalar offsets.

**Evidence.** The proof uses pairwise intersection of intervals. Exhaustive synthetic checks covered 18,750 grouped configurations and 9,375 with individual losses. A separate cost comparison covered 72 menu and budget cases. See NPC-ASTRO-000000021 and NPC-MATH-000000068.

**Limits.** This is a mathematical planning result. No new sky detection or observing claim. More nuisance coordinates may require larger conflicting sets.

**Reuse.** Group common outages before counting deletion distance. In the individual-loss model, collapse interchangeable visits to multiplicities.

[Nights.md](../additions/grouped-visits/Nights.md)
