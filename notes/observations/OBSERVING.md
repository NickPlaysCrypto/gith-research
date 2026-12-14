# How many observations does the model actually require?

[Research decision](README.md) · Audit · Width solver · Adaptive check

## State the decision before counting observations

An explanation is a set of possible measurement vectors, including all allowed nuisance parameters. Two explanations can be distinguished in advance precisely when their possible observations are disjoint. For observed data report each of the four outcomes separately. Either one model survives, both survive, or neither survives. Failure of both is evidence against the assumed family or bounds.

With scalar visits, an independent offset per fit, per-row hard radii A and B and q arbitrary visits per explanation, write pᵢ−rᵢ for the difference of the two centred predictions. **Observability.trimmed** proves an equivalence. After *every* removal of at most 2q coordinates the retained range must be strictly greater than 2(A+B). An empty retained set cannot separate. Equality permits a common observation. The two fits can discard different visits. In contrast, rejecting one fitted model on an already observed vector with q faults only allows it q deletions.

This is bounded-error decoding after eliminating an offset. Different offsets per spectrograph require within-instrument contrasts. For general shared linear nuisance terms replace half the range by the best maximum absolute residual after regressing the prediction difference on the nuisance columns for that retained subset. This follows by subtracting the fits and splitting each covered residual between the two error allowances. Keep a single shared deletion budget. Multiple measurements of the same exposure do not buy independent faults. Correlated errors may require a joint feasible set instead of row intervals.

## The same schedule against every orientation

Let F be any real linear map from coefficients in a normed space to a table of predictions. Compare all coefficients of norm ≥L with all coefficients of norm ≤C, for 0≤C<L. Let W be the infimum over unit vectors u and deletions of ≤2q visits of the range of F(u) on the remaining visits.

**Observability.radial** proves the exact pointwise criterion. Every retained range in every direction, multiplied by L−C, must exceed 2(A+B). The triangle inequality gives sufficiency by normalizing the difference of the coefficients. Necessity takes aligned coefficients Lu and Cu. In a nontrivial finite-dimensional space with a finite table the minimum is attained, so this becomes

    (L−C) W > 2(A+B).

The pointwise form avoids a false strict-infimum claim in infinite dimensions. A fixed reference shape with a varying scale is the one-dimensional case. In two dimensions use xᵢ=(cos νᵢ, sin νᵢ) at the true anomaly of each date and F(u)ᵢ=⟨xᵢ,u⟩. The eccentric constant term is absorbed by the fitted offset. The same date-dependent anomalies must apply to both fits. Each may choose its own orientation continuously. This covers an eccentric Keplerian with fixed period, eccentricity and periastron epoch.

For equal measurement allowance w, two coherent orbits require (L−C)W>4w. If the null may choose a different value anywhere in [−C,C] on each visit, fold its cap into its error radius and set its coefficient to zero. Then LW>2(C+2w). These are different observational questions. If the two fits can choose different timings, the common linear map assumption fails. Optimizing separately for each rival also fails to give one schedule that works for all of them.

### Exact decisions on archived dates

W is the minimum width of a strip containing all but 2q points. A narrowest strip has a supporting chord unless the answer is zero. For a fixed retained polygon the width between successive changes of the supporting vertices is a nonnegative sinusoid, hence concave. Check every input chord normal. For each, sort integer projections and take the narrowest contiguous window covering the required count. Compare squared widths as fractions. Repeated coordinates retain their multiplicity. [Erickson et al.](https://jeffe.cs.illinois.edu/pubs/pdf/halfslab.pdf) studied narrow slabs with outliers. [Tolerant Helly theory](https://arxiv.org/abs/2109.03030) gives context for short certificates. No priority claim for either method.

On the same menus of 399 sources, set C to the nominal K, L to 1.25K, and q=1. Use the first previously eligible time per later visit. The known-orientation comparison uses the nominal template. For the other two columns the alternative permits every orientation. Replay uses rounded K-scaled coordinates in mm/s, rejects near-boundary cases if a margin is within 5 mm/s, rechecks the earlier benchmark and counts sources with sparse menus in the denominator.

| Per-visit w in km/s | Known orientation | Both orbits coherent, unknown orientation | Null free at every visit |
|---|---:|---:|---:|
| 0.05 | 321 | 196 | 0 |
| 0.30 | 177 | 74 | 0 |
| 1.50 | 10 | 4 | 0 |
| 3.00 | 1 | 0 | 0 |

These are counts of menus that can force a decision under assumptions. They say nothing about the actual noise distribution, the success of an estimator or the prevalence of any binary type.

## Ideal designs and an odd-number effect

Place n visits anywhere on the true-anomaly circle, k=2q and n≥k+3. Some arc of k+1 consecutive gaps has length at least (k+1)2π/n by averaging. Remove its k interior visits. Project toward the empty arc's midpoint. This upper bounds every design by

    W ≤ 1+cos((k+1)π/n).

With ≤k+2 visits the retained points may lie on a line, giving zero width. For **odd n** the regular polygon attains the upper bound. Put h=π/n. For any direction the closest vertex is at angular distance t∈[0,h]. The j-th closest distance, counting from zero, is jh+t for even j and (j+1)h−t for odd j. In the opposite direction replace t by h−t. At fixed projection it suffices to delete j observations from the top and k−j from the bottom. Since j and k−j have the same parity, the two new distances a,b sum to (k+1)h. Thus cos a+cos b≥1+cos(a+b), proving the lower bound. This trigonometric argument is written mathematics, checked numerically on small grids.

Doubling the angles permutes an odd regular polygon. Consequently the **same design** maximizes worst retained range for both cos(ν+ω) and cos²(ν+ω), the latter with half the range. The squared component matters if width varies with squared velocity separation. This connection needs a centered shape, constant profile weights and a separate physical lower bound on the variance change.

### What happened to six visits?

Use the smaller of the two original chronological floors as the hypothetical persistent L. These scenarios predate the profile stress test and are conditional design calculations. Take w=0.05 km/s, one bad visit per rival, one instrument, prebooked dates and ideal access to arbitrary anomalies, including repeats on different cycles.

| Ideal minimum | 68-day example | 588-day example |
|---|---:|---:|
| Envelope null, known orientation at both extrema | 6 | 6 |
| Coherent null, both orientations completely unknown | **5** | **7** |
| Envelope null, alternative orientation within ±3 marginal errors | **9** | **36** |
| Envelope null, full alternative rotation | 42–43 | 65 |

For the coherent rows, 4w/(L−C) is 0.58464 and 1.13552. Use the universal upper bound at n=4,6 and the odd construction at n=5,7. The excess range margins are 36.38 and 15.32 m/s. If each fit can perturb each anomaly by up to ε radians, the unit-circle chord moves by at most ε. A sufficient margin is (L−C)W−4w > 2(L+C)ε with W>2ε, by the Lipschitz bound on each projection. This allows only 0.0275° and 0.0156° respectively by this conservative test. Failure of that sufficient condition leaves the decision open.

For the restricted envelope calculation put d=2(C+2w)/L and α=arccos(d−1). The orientation half-ranges γ are 12.033° and 45.813°, with α of 12.911° and 8.420°. For m=3 and 12 equally spaced centers from −γ to γ, alternate nominal maximum and minimum, repeating each center on three distinct visits. Adjacent spacing s=2γ/(m−1) is below α. For rotation between two centers the contrast is at least cos u + cos(s−u) ≥ 1+cos s > d. Both sets survive any two deletions. The smaller margin in the second example is only 3.24 m/s.

- For 36, every orientation requires three predictions above d−1 and three below 1−d in normalized velocity. Otherwise remove the at most two offending points. Six evenly spaced orientations across the interval have pairwise disjoint positive and negative caps of half-width α, forcing 36 visits.
- For 9, order the projections at each endpoint. Deleting any two extremes forces three disjoint low/high pairs, each with gap >d. With at most eight visits the twelve signed terms across the endpoints reuse at least four visits. Each reused visit contributes at most 2 cos γ because γ<45°. Thus the sum is ≤4+8 cos γ=11.82422, below 6d=11.84831.

The code checks all projection crossings and endpoints. For full rotation use the upper bound and the odd construction, leaving n=42 unresolved here. These are ideal mathematical costs. No joint ephemeris, visibility, weather or facility precision guarantees are available.

## Feedback as an observing resource

Suppose there are two fixed bands of dates, and every high-amplitude rival predicts a cross-band difference greater than 2C+4w in absolute value on **every** pair. A low fit permits arbitrary clean values within C+w of its offset. Each rival may discard q visits. Draw an edge when a measured cross-band difference exceeds 2C+2w. Every low fit has only nonedges between its good visits. Every high fit has only edges there.

Start with q+1 visits in each band. Keep every low and high good-set candidate consistent with these edges. If either collection empties, stop and record which hypotheses remain. For each band let m be the largest number of jointly good visits in that band for any surviving low/high pair. No pair can share a good visit in both bands. To see why the maxima cannot both exceed q, note that crossing the low fit of one maximizing pair with the high fit of the other would leave at least one shared good visit in each band. Query a band with m≤q. Its maximum rises by at most one. The other never increases. At 3q+2 visits any surviving pair would share at least q+2 visits in a single band, contradicting the invariant. Thus **five consumed visits can suffice in place of six fixed visits** when q=1.

For a matching lower bound include a rival with all centred predictions in [−L,L], L≤2(C+2w). On the first 2q+1 queries respond within w of that rival, clipping each sign half toward its midpoint ±L/2 just enough to fit a low interval of radius C+w. At least q+1 answers fit one such low interval. The low fit drops the others. Answer the next q queries from that interval, letting the high fit drop those q. This keeps both explanations alive through 3q+1 visits regardless of the policy. The argument assumes this rival belongs to the class and the envelope null is genuinely free at each visit.

Enumeration checks every binary comparison history along the policy for q=0,1,2, including impossible histories, with maxima 2,5,8 visits. [Maharjan and Watson, Observation 3](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.26) give the same count for two-bit AND under faulty queries. Here the clean answers can vary and the overall offset is unknown. The proof needs feedback in time and capacity for 2q+1 opportunities in each band. If reservations cannot be released there may be no time saving. Neither target has demonstrated those observing conditions.

### Why velocity peaks can be the wrong dates

For a known shape x∈[−1,1], write T=C+2w, T<L≤2T and a=2T/L−1. Suppose a second, separately decisive test compares a constant width to d₀+h x² for h>0, with independent fitted offsets, variance half-width u and r=4u/h. The two tests may fail on different visits. For q=1 the velocity condition forces three visits with x>a and three with x<−a, by trial offsets ±(L−T). If 1−a²≤r<1 all six can lie within one variance interval of allowed range r. Any schedule of at most eight can lose all its other points to two deletions. Triples at −1,0,1 attain nine. For r<1−a², triples at −1 and any b with a<b<√(1−r) attain six. For r≥1 no schedule suffices. This illustrative 6/9/impossible rule assumes two separately decisive tests, known phase and a calibrated h. Broad-band flux alone does not supply h.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
