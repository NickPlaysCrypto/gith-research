# A three-scan consistency test for Gaia astrometry

**Research note · 13 December 2026 · exploratory**

## Finding

Three measurements can rule out a proposed upper bound on sky-plane displacement without a fitted orbit. In a test with 333 Gaia DR4 orbital solutions and 333 comparison sources, 30 sources in each group exceeded the historical threshold of 1.15 milliarcseconds per day (mas/day). The test can identify individual groups of measurements that need examination. We found no enrichment at this threshold.

## Derivation

Let nᵢ = (sin ψᵢ, cos ψᵢ) be the along-scan direction, p ≥ 0 an unknown parallax, fᵢ the supplied parallax factor and xᵢ the remaining position in a local tangent plane. Assume

    |yᵢ − p fᵢ − nᵢ · xᵢ| ≤ eᵢ.

Take three increasing times. With cyclic indices define wᵢ = sin(ψⱼ − ψₖ), z = Σ wᵢyᵢ and q = Σ wᵢfᵢ. The angle identity Σ wᵢnᵢ = 0 eliminates any constant position. Subtract the middle position from all three. If both adjacent displacements are bounded by speed V times the respective time differences, the triangle inequality gives

    |z − p q| ≤ Σ |wᵢ|eᵢ + V D
    D = |w₁|(t₂ − t₁) + |w₃|(t₃ − t₂).

For zq ≤ 0 the minimum of the left side over p ≥ 0 is |z|. Otherwise it is zero. With D positive this yields a conservative lower bound on the larger of the two average displacement rates. Subtract the error budget, divide by D and clip below at zero. We return zero for D ≤ 10⁻¹². An inconclusive triple carries no evidence for a good orbit.

[Geometry.lean](../../formal/astrometry/Geometry.lean) proves the cancellation, projected displacement bound, parallax inequality and closure inequality. The [historical theorem](../../formal/astrometry/triplet.lean) treats Gaia 4999856267763593088. Conditional on its stated sine bounds, coordinates, errors and parallax factors, both adjacent rates cannot be ≤ 1.15 mas/day. Its archived fitted proper motion plus the estimated maximum orbital rate is 0.07414 mas/day, a numerical discrepancy exceeding a factor of 15. The latter calculation depends on the fit. Neither bound identifies a cause.

## Comparison design

We used the first region 000 [Gaia DR4 epoch astrometry](https://gea.esac.esa.int/archive/documentation/GDR4/Gaia_archive/chap_datamodel/sec_dm_astrometry/ssec_dm_epoch_astrometry.html) Golden Sample file and the pure Orbital cuts in the [main study](PAPER.md). The last source in the file was excluded to avoid a partial series at the shard boundary. We excluded the twelve historical dossiers. Targets can overlap the first velocity cohort. The unit here is the astrometric transit. We removed blended and multipeak observations, applied the existing CCD quality and clipping procedure, combined CCDs with inverse-variance weights and required at least 17 ordered transits.

For each target in increasing source-ID order, choose a comparison source from the same shard outside the catalog cuts. Draw a pool up to four times the target count with seed 20261213. Match greedily without replacement by Euclidean distance in log transit count and log median formal error. Comparison sources need not be single stars. For a separate simulation, replace target measurements by independent, centered Gaussian errors at their reported scales, retaining actual times and scan directions.

Evaluate consecutive triples spanning at most one day, with eᵢ = 3σᵢ. Retain the largest lower bound per source. The speed threshold comes from the earlier case study. The comparison and the matching procedure are exploratory.

| Sample | Sources | With triples | Triples | Positive floor | Above 1.15 mas/day |
|---|---:|---:|---:|---:|---:|
| Orbital solutions | 333 | 331 | 8,339 | 40 | 30 |
| Comparison sources | 333 | 330 | 8,353 | 46 | 30 |
| Independent Gaussian simulation | 333 | 331 | 8,339 | 0 | 0 |

At 1.15 mas/day, 28 pairs exceeded the threshold only on the target side, 28 only on the comparison side and two on both sides. All source counts retain the two or three series without a qualifying triple as having no flag. The number of overlapping triples cannot be used as an independent sample size.

## Interpretation

The noise simulation omits real motion and instrumental correlations. One simulation per series cannot calibrate a false-alarm probability. The matched groups can differ in color, crowding, cadence, scan geometry and actual motion. Floating-point trigonometry and near-zero products zq warrant an interval check before acting on any particular flag. The aggregate calculation is numerical.

An appropriate use is to show the three input observations alongside a candidate fit. A discrepancy can indicate large motion, underestimated error, calibration structure or blending. Automatically discarding the middle observation would erase precisely the mismatch this test exposes.

Results · Historical quantities · Implementation · Replay

Data credit goes to ESA Gaia and DPAC. See the [main manuscript](PAPER.md#evidence-and-credits) for the full acknowledgement.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
