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

<a id="dark-mass"></a>

## A lower bound from orbital geometry

**Conditional result** · `dark-mass`

Under the dark-photocentre equation use the smallest allowed angular axis and the largest allowed parallax and period. A rational comparison then tests a proposed companion mass floor. A luminous secondary or an invalid orbital fit changes the inference.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="face-on"></a>

## Astrometry can permit a face-on solution

**Negative result** · `face-on`

A scaled isometry with G = −A and F = B yields an alternative face-on projection. Two archived examples admit fits under supplied design intervals. Nonzero velocity predictions from a preferred solution need separate support.

[Source or related work](../formal/astrometry/face.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="tilt"></a>

## Check both orientation branches

**Reusable method** · `tilt`

Separate both (A+G,B−F) and (A−G,B+F) from zero relative to parallax. In a sensitivity example, dropping a three-row visit or shifting periastron by seven days restored a face-on fit. Each bound freezes the nonlinear shape.

[Source or related work](../notes/gaia/PHASE.md)

<a id="three-scans"></a>

## Eliminating a common position from three scans

**Reusable method** · `three-scans`

Sines of opposing scan-angle differences cancel the unknown common position. A certificate can then lower-bound motion without selecting an orbital fit. The interpretation still depends on timing, error and parallax assumptions.

[Source or related work](../formal/astrometry/triplet.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="scan-control"></a>

## A speed floor failed to distinguish controls

**Negative result** · `scan-control`

A three-scan floor exceeded 1.15 mas/day in 30 of 333 targets and 30 of 333 matched controls. This exploratory comparison cautions against interpreting motion alone as evidence for a dark companion.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="velocity"></a>

## Velocity variation after deleting epochs

**Reusable method** · `velocity`

Slide a candidate band to the smallest retained upper endpoint. This reduces real-valued feasibility to finitely many tests. With intervals of three reported errors, a constant fit covered at most 24 of 42 measurements in the worked case.

[Source or related work](../formal/astrometry/range.lean)

<a id="signed-scale"></a>

## Corrected timing for a shared velocity scale

**Correction** · `signed-scale`

For Gaia 2682965155260322688 the adopted time column already includes the Rømer delay. With at least 37 of 42 rows and the fixed template, the corrected scale interval is [−54254188/36371905, −7044519/12155507]. This supersedes the double-delay calculation. Interpretation depends on the template orientation.

[Source or related work](../formal/astrometry/range.lean)

<a id="sign-breakdown"></a>

## A sharp sign-deletion threshold

**Reported result** · `sign-breakdown`

For a common offset and fixed orbit shape the sign survived any 17 deletions from a 42-row table. In a second 16-row table one omission admitted zero. Thresholds depend on the supplied intervals and do not classify an object.

[Source or related work](../formal/astrometry/Sign.lean)

<a id="sign-proxy"></a>

## Selecting signs that survive later visits

**Observation** · `sign-proxy`

Of 2,717 eligible retrospective sources a frozen rule selected 246 and matched 239 later signs. A precision ranking matched 219 and a post hoc regression 240. These methods choose different objects and later signs are proxy labels.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="common-orbit"></a>

## Agreeing signs can hide incompatible scales

**Negative result** · `common-orbit`

Among 239 later slope agreements in one examined region, 32 admitted no common offset and scale at the three-error tolerance. A third measurement at repeated nominal velocity tests consistency beyond a directional match.

[Source or related work](../formal/astrometry/Discriminate.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="block-loss"></a>

## Exclude alternatives after losing one observing block

**Reusable method** · `block-loss`

Combine a rational approximate inverse with a separating vector. If the witness block sets have empty intersection, no single deleted block disables all witnesses. The supplied numerical intervals remain assumptions.

[Source or related work](../formal/astrometry/phase.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="doppler"></a>

## Five Doppler phases and a two-mask model

**Conditional result** · `doppler`

For two invertible mask mixtures at a frequency and its double, five distinct inputs constrain hidden relative phases up to common scaling or inversion. Four can fail. Good synthetic prediction alone does not identify motion.

[Source or related work](../formal/astrometry/Separation.lean)

<a id="visits"></a>

## A phase-independent amplitude test

**Conditional result** · `visits`

In the specified amplitude regime the bounded-null argument requires six visits when each model may discard one arbitrary visit. Changing the error model or allowing a different number of discarded visits changes the design question.

[Source or related work](../formal/astrometry/Budget.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="asteroids"></a>

## Recovering a known asteroid on a fourth night

**Observation** · `asteroids`

At the same 3 arcsecond cutoff, a quadratic predictor recovered 7 of 68 fresh windows and a Sun-only fit with observer parallax and light time recovered 52. There were 24 numbered objects and one true fourth tracklet per test. Field false matches were not measured.

*Summary only. This edition does not include the underlying data or full argument.*
