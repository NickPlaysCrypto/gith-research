# When does a Gaia radial-velocity series force the orientation of an astrometric orbit?

**Methods manuscript · 13 December 2026 · local draft for review**

## Abstract

A velocity fit can favor one orientation of a catalog orbit even when a few measurements determine the choice. We ask whether *every* fit within specified error and omission limits has the same orientation. For a fixed orbital template and one free systemic velocity, we compute all compatible signed amplitudes and provide Lean certificates for a nonempty fit and exclusion of the opposite sign. The certificates cover 658 training series drawn from 4,410 eligible Gaia DR4 orbital solutions. A rule requiring stability after each single observing visit was removed selected 246 of 2,717 sources in a second sky region. Of these, 239 agreed with the slope sign in later Gaia observations. At the same coverage, regression ranked by formal precision gave 219 agreements. A post hoc ranking adjusted for residual scatter gave 240. The evidence supports an auditable robustness guarantee under explicit assumptions. It leaves open whether that guarantee improves prediction over scatter-adjusted regression.

## 1. Scientific question

Sky projections can leave the direction of line-of-sight motion ambiguous. Given a published orbital solution and time-tagged spectroscopy, how many observations would need to be inconsistent with the assumed error bounds before the opposite orientation became possible? A pipeline can report this sensitivity even when another estimator predicts the same sign.

[Bashi et al.](https://arxiv.org/abs/2612.02782) use Gaia spectra to characterize astrometric binaries. [Blomme et al.](https://arxiv.org/abs/2612.04042) describe the epoch products and their flags. [An et al.](https://arxiv.org/abs/2612.09953) illustrate the value of independent spectroscopy for candidate assessment. Bounded-error estimation with exceptional observations and intersections supported by subsets have established precedents in [Jaulin and Walter](https://doi.org/10.1109/TAC.2002.804479) and [Carbonnel et al.](https://www.lirmm.fr/~trombetton/publis/qinter_aaai_2014.pdf). We study a particular two-parameter reduction, its checkable exclusion witnesses and its empirical behavior under a chronological split. We make no priority claim.

## 2. A finite reduction and a certificate

For orbit period P, inclination i, eccentricity e, argument ω and true anomaly ν at the measured epoch, use the fixed template

    vᵢ = K [cos(νᵢ + ω) + e cos ω]
    K  = 2π (a₀ / ϖ) AU sin i / [P √(1 − e²)].

Here a₀ and parallax ϖ are in the same angular units, P is converted to seconds and AU to km. The scale absorbs a mismatch in amplitude between photocentric and spectroscopic motion. Its sign refers to this catalog convention. The measured velocity itself may have either sign because the offset is unrestricted.

For n training rows, let k = n − ⌊n/10⌋ and rᵢ = 3σᵢ. We seek all real scales a for which a single real offset g satisfies at least k inequalities

    |yᵢ − g − a vᵢ| ≤ rᵢ.

The implementation rounds y, v and σ separately to the nearest millimetre per second before multiplying the width. All subsequent strip calculations use rational arithmetic. Three reported errors define a sensitivity experiment with no simultaneous coverage interpretation.

**Projection.** Fix a scale and any feasible subset. Its largest lower endpoint yⱼ − rⱼ − a vⱼ is itself a feasible offset, since all retained upper endpoints exceed or equal that value. Conversely a lower endpoint contained in k intervals supplies a witness. For each of n possible pivots, each row restricts a to a closed interval, the whole line or the empty set. Sweep endpoints with openings first at ties, retain depth at least k and merge the union across pivots. This takes O(n² log n) comparisons, excluding rational bit costs. Singleton and disconnected components survive. A sign is reported only if this nonempty union lies strictly on one side of zero.

**A sharp special case.** Suppose an all-row fit exists at b < 0. Interpolating its offset and scale toward any other fit preserves each row retained by that fit. Hence a nonnegative fit on k rows exists exactly when a constant fits k rows. If a constant fits at most c < n rows, the largest sign-safe omission count is n − c − 1. Reversing the template covers the other orientation. [Projection.lean](../../formal/astrometry/Projection.lean) proves the pivot reduction for arbitrary finite tables, interpolation and the zero-crossing equivalence. The general case needs the full union or an exclusion check. A gap around zero alone need not settle the sign.

**Proof objects.** We flip a template when necessary so the target sign is negative. A rational witness supplies a feasible fit. To rule out a ≥ 0, eliminate g between each ordered pair of retained rows. A single impossible inequality or a lower bound exceeding an upper bound identifies at most four rows that cannot all be retained. Branch on dropping each implicated row until no omission budget remains. [Reject.lean](../../formal/astrometry/Reject.lean) checks this tree for arbitrary real a and g. Exponential growth in the omission budget limits this implementation. The emitter accepts budgets up to five. The numerical sweep is separately tested against exhaustive subset elimination on small instances.

For the visit test, remove each complete training visit in turn and require the same forced sign with zero further removals. Each of the 246 passing replication sources happened to have a common all-row witness. Visits.lean.in uses this witness and checks every supplied visit exclusion. The theorem covers the supplied index lists. Time grouping, sign normalization, selection, floating-point orbit evaluation, rounding and correspondence to ESA tables remain outside the proof.

## 3. Design and sample

We used two disjoint Gaia source-ID intervals 0, 2⁵⁵) and [2⁵⁵, 2⁵⁶). The [first protocol preceded analysis of the new velocity files. The visit protocol followed exploratory analysis of region 000 and preceded retrieval of region 001. These were local freezes without external timestamps. Twelve historical examples were excluded. See the archive hashes and query and cuts.

We selected pure Orbital entries from the [Gaia DR4 two-body table](https://gea.esac.esa.int/archive/documentation/GDR4/Gaia_archive/chap_datamodel/sec_dm_non--single_stars/ssec_dm_nss_two_body_orbit.html) with positive parallax, 30–3,500 day periods, eccentricity below 0.95 and usable orbital elements. We kept valid single-source velocities with finite values, positive uncertainties and unique transit IDs, removing flags for suspected double lines and emission. We use the barycentric times supplied in [obs_time_rv](https://gea.esac.esa.int/archive/documentation/GDR4/Gaia_archive/chap_datamodel/sec_dm_spectroscopy/ssec_dm_rvs_epoch_parameters_single.html).

| Sample flow | 000 | 001 |
|---|---:|---:|
| Catalog solutions screened | 4,701 | 7,341 |
| No usable velocity | 2,472 | 3,776 |
| Fewer than 12 usable epochs among remaining sources | 509 | 831 |
| Chronological split failed | 27 | 17 |
| Eligible sources | 1,693 | 2,717 |
| Training epochs | 28,870 | 45,496 |
| Held-out epochs | 17,828 | 25,994 |

Reserve the last third rounded up and move any visit crossing the boundary wholly into test. Consecutive gaps below one day join rows into visits. Require at least eight training and four test epochs. Eligibility uses timestamps, data availability and quality flags across the series. Fit and freeze coefficients and scale sets on the training prefix before scoring. The catalog orbit can use the full astrometric baseline, so the test is retrospective.

The outcome is agreement with the sign of a weighted least-squares slope on the later velocities against the same template with a fresh offset. This sign selects the better of the two constrained signs for squared error. Ties are unknown. No ties occurred in the principal comparisons. This outcome can itself be wrong. We also test actual predictions using the original training coefficients and measure unweighted RMS on later rows.

The prespecified comparator ranks absolute training slope divided by its formal standard error using weights 1/σ². It retains as many sources as the tested rule. The selected sets can differ. We resample eligible sources jointly with replacement 2,000 times, rematch counts in each draw and report central percentile intervals. The negative control permutes paired velocity and uncertainty within each split and source, with fixed seeds. It disrupts time alignment and need not preserve correlated instrumental errors.

## 4. Results

| Rule and region | Coverage | Later agreement | Formal ranking at equal count | Difference in percentage points, 95% interval |
|---|---:|---:|---:|---:|
| Omission rule, 000 | 263/1,693 | 233/263 (88.59%) | 239/263 | −2.28 [−6.81, +1.69] |
| Omission rule, 001 | 395/2,717 | 358/395 (90.63%) | 347/395 | +2.78 [−1.24, +6.25] |
| Visit rule, 001 | 246/2,717 | 239/246 (97.15%) | 219/246 | +8.13 [+3.94, +12.79] |

The original omission rule showed no clear advantage in either region. We found 19 and 33 disconnected sets and 167 and 314 empty sets at three errors. At two errors the rule called 501 and 764 sources. At four it called 148 and 212. Widening strips can restore feasibility while admitting the other sign. The shuffled omission controls agreed in 39/80 and 59/134 cases. The shuffled visit rule made only five calls with two agreements.

The first region produced 149/153 agreements under an exploratory visit test. The frozen replication rule abstained on 2,471 sources, covering 9.05% of eligible region 001. Only 150 of its selections overlapped the formal ranking. Weighted regression on the very same 246 sources also agreed 239 times. The observed improvement over the formal ranking therefore arises in which sources were selected.

**A stronger comparator.** After examining replication, we divided the formal ranking statistic by the square root of training χ²/(n−2). This residual-adjusted ranking selected 176 sources in common with the visit rule and agreed in 240/246 cases (97.56%). The paired difference was −0.41 points [−2.75, +1.56]. The comparison is exploratory. There is no demonstrated predictive advantage over this baseline, and the interval does not establish equivalence.

**What did visit deletion add?** In a post hoc decomposition, 273 of 395 replication calls admitted a full-table fit. If every visit is within the original omission budget, the full fit remains feasible and every refit inherits the sign. This explained 45 passes, with 41 later agreements. A further 201 passed despite at least one larger visit, with 198 agreements. Of the 27 full fits that failed the visit rule, 22 agreed. The remaining 122 calls lacked a full fit and gave 97 agreements. The decomposition describes a selection effect and does not isolate a causal benefit.

**Predictive residuals.** Over all eligible sources the weighted orbit fit beat the training constant in held-out RMS for 1,105/1,693 and 1,707/2,717 sources. Median constant-to-orbit RMS ratios were 1.044 [1.035, 1.058] and 1.034 [1.026, 1.044]. These comparisons concern regression predictions across the full sample. The sign certificate alone does not specify a point prediction.

## 5. Sensitivity, limitations and archival correction

We changed period, periastron epoch, argument and eccentricity one at a time by one reported marginal error in both directions. Of 263 region 000 calls, 247 had eight valid trials and 204 retained the original sign in all eight. Four sources reversed at least once. Other trials could become infeasible. This diagnostic ignores covariance, particularly important near circular orbits. The [phase note](PHASE.md) explores a related orientation failure. The [scan note](SCANS.md) tests how often the assumed row bounds conflict with short-baseline astrometry.

An audit found that the earlier downloader applied a barycentric correction twice. The largest change among the two historical test series was 361.58 seconds. We preserved the checkpoint and recomputed both series from corrected times. For Gaia 2682965155260322688 the sharp omission limit remains 17 of 42, with exact feasible scale interval [−54254188/36371905, −7044519/12155507] for at least 37 retained rows. For 5472171347404545152 even one omission can admit a constant. On a 1,440-point phase grid at unit absolute amplitude, 56 and 1,098 offsets respectively admitted all rows. The phase counts are numerical sensitivity checks. The benchmark used corrected timing throughout.

The 658 sign certificates and 246 additional visit statements establish deterministic properties of exported training tables. The two cohorts share mission systematics and cover adjacent sky regions. No independent instrument, identification of a companion, discovery classification or joint error guarantee follows. A prospective comparison should freeze both ranking rules and test independently sourced velocities while propagating orbital covariance and instrument offsets.

## Evidence and credits

Primary results · Replication · Stronger comparator · Visit decomposition · Perturbations · Historical revision · Proof manifest · Replay instructions

This work uses [ESA Gaia](https://www.cosmos.esa.int/web/gaia) DR4 data processed by the Gaia Data Processing and Analysis Consortium (DPAC). National institutions, particularly those participating in the Gaia Multilateral Agreement, fund DPAC.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
