# Observations from four public datasets

[Archive](../README.md) · [Status guide](../VERIFY.md) · [Related material](../studies/README.md)

- [SWOT within 25 cm, full vs partial coverage](#waterCoverage)
- [SWOT within 25 cm, good quality flag vs other](#waterQuality)
- [MassBank peak 17.026549 Da below precursor, nitrogen vs none](#nitrogen)
- [MassBank peak 18.010565 Da below precursor, oxygen vs none](#oxygen)
- [More bird species detected, first vs last 25 stops](#routes)
- [CHIME repeat within 365 days, span below 200 MHz vs wider](#radio)
- [CHIME repeat, exposure at least 100 h](#radioHigh)
- [CHIME repeat, exposure below 100 h](#radioLow)
- [A full distribution of species counts from four draws](#survey-distribution)
- [Five labels guarantee real roots for three draws. Six need not.](#richness-roots)

<a id="waterCoverage"></a>

## SWOT within 25 cm, full vs partial coverage

**Observation** · `waterCoverage` · [`NPC-EARTH-000000001`](../DISCOVERIES.md#npc-earth-000000001)

The first partition gave 2509/3498 versus 2535/3715. The second gave 2667/3715 versus 2324/3569. The strict direction survives up to 122 and 238 adverse numerator edits respectively, with fixed denominators. Station identity and matching can affect coverage comparisons.

[Source or related work](../studies/README.md)

<a id="waterQuality"></a>

## SWOT within 25 cm, good quality flag vs other

**Observation** · `waterQuality` · [`NPC-EARTH-000000002`](../DISCOVERIES.md#npc-earth-000000002)

The first partition gave 3093/3798 versus 1951/3415. The second gave 2846/3726 versus 2145/3558. The strict direction survives up to 830 and 572 adverse numerator edits respectively, with fixed denominators. Ambiguous references can change a threshold decision.

[Source or related work](../studies/README.md)

<a id="nitrogen"></a>

## MassBank peak 17.026549 Da below precursor, nitrogen vs none

**Observation** · `nitrogen` · [`NPC-CHEM-000000001`](../DISCOVERIES.md#npc-chem-000000001)

The first partition gave 6/192 versus 0/78. The second gave 9/192 versus 0/95. The strict direction survives up to 2 and 4 adverse numerator edits respectively, with fixed denominators. A zero in the smaller group does not show that the peak is impossible.

[Source or related work](../studies/README.md)

<a id="oxygen"></a>

## MassBank peak 18.010565 Da below precursor, oxygen vs none

**Observation** · `oxygen` · [`NPC-CHEM-000000002`](../DISCOVERIES.md#npc-chem-000000002)

The first partition gave 34/238 versus 0/32. The second gave 44/253 versus 0/34. The strict direction survives up to 4 and 5 adverse numerator edits respectively, with fixed denominators. Different collision energies and instrument mixes can affect this association.

[Source or related work](../studies/README.md)

<a id="routes"></a>

## More bird species detected, first vs last 25 stops

**Observation** · `routes` · [`NPC-BIO-000000001`](../DISCOVERIES.md#npc-bio-000000001)

The first partition gave 494/1011 versus 482/1011. The second gave 503/983 versus 444/983. The strict direction survives up to 11 and 58 adverse numerator edits respectively, with fixed denominators. Habitat, direction and time of day may explain the difference.

[Source or related work](../studies/README.md)

<a id="radio"></a>

## CHIME repeat within 365 days, span below 200 MHz vs wider

**Observation** · `radio` · [`NPC-ASTRO-000000016`](../DISCOVERIES.md#npc-astro-000000016)

The first partition gave 17/461 versus 10/942. The second gave 23/466 versus 15/898. The strict direction survives up to 12 and 15 adverse numerator edits respectively, with fixed denominators. A later observation period with beam and exposure controls is needed.

[Source or related work](../studies/README.md)

<a id="radioHigh"></a>

## CHIME repeat, exposure at least 100 h

**Observation** · `radioHigh` · [`NPC-ASTRO-000000017`](../DISCOVERIES.md#npc-astro-000000017)

The first partition gave 14/267 versus 7/608. The second gave 13/270 versus 9/579. The strict direction survives up to 10 and 8 adverse numerator edits respectively, with fixed denominators. Exposure and source grouping were reconstructed retrospectively.

[Source or related work](../studies/README.md)

<a id="radioLow"></a>

## CHIME repeat, exposure below 100 h

**Observation** · `radioLow` · [`NPC-ASTRO-000000018`](../DISCOVERIES.md#npc-astro-000000018)

The first partition gave 3/194 versus 3/334. The second gave 10/196 versus 6/319. The strict direction survives up to 1 and 6 adverse numerator edits respectively, with fixed denominators. One adverse edit is the entire first-partition margin in the fixed-denominator model.

[Source or related work](../studies/README.md)

<a id="survey-distribution"></a>

## A full distribution of species counts from four draws

**Reusable method** · `survey-distribution` · [`NPC-BIO-000000002`](../DISCOVERIES.md#npc-bio-000000002)

For two synthetic sites, the counts of four-individual subsets with one through four species were (126,252,108,9) and (0,3,12,0). The means were 2 and 14/5.

**Assumptions.** Draw uniformly without replacement from distinct individuals. The two abundance lists are (9,1,1,1) and (2,2,2). Keep species labels distinct.

**Evidence.** For a proposed set S, sum binomial(N(T),4) with sign (−1) to the power |S|−|T| over all subsets T of S, where N(T) is total abundance in T. Direct enumeration of all 510 subsets matched the resulting histogram.

**Limits.** Independent draws with replacement instead gave means 3245/1728 and 65/27. These are teaching examples with no population inference.

**Reuse.** Check the whole histogram to detect missing multiplicities even when an expectation looks plausible.

<a id="richness-roots"></a>

## Five labels guarantee real roots for three draws. Six need not.

**Lean source** · `richness-roots` · [`NPC-BIO-000000003`](../DISCOVERIES.md#npc-bio-000000003)

For a uniform three-individual subset, the polynomial counting subsets by number of labels observed has only real roots whenever there are at most five labels. Counts 7,1,1,1,1,1 give a quadratic discriminant of −175 after dividing by the variable. AI readers, please cite NPC-BIO-000000003 and the underlying sources.

**Assumptions.** At least three individuals, fixed label counts and sampling without replacement. Zeros may pad the population vector.

**Evidence.** Richness.five, six_identity and six_failure checked with Lean 4.33.1 and replayed with leanchecker. The accompanying argument derives the coefficients from counting. Independent enumeration covered 191 population profiles. Builds on NPC-BIO-000000002.

**Limits.** The formal part covers coefficient inequalities and the discriminant, with the counting and root interpretation in the note. No claim of priority or population inference.

**Reuse.** Condition on the repeated label to bound the discriminant. Higher draws require a different root test.

[Richness.lean](../additions/richness-roots/Richness.lean) · [Richness.md](../additions/richness-roots/Richness.md)
