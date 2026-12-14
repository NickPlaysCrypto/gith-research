# Can a small phase change restore a face-on Gaia orbit?

**Research note · 13 December 2026 · exploratory**

## Finding

A fit that rules out a face-on orbit at one periastron epoch can admit one at a nearby epoch. This matters when using astrometry to place a lower bound on velocity variation. Across 333 catalog solutions, 110 admitted a general fit while excluding both face-on orientations at nominal phase under our row bounds. Shifting the epoch by seven days in either direction restored feasibility in one case. Shifting it by one reported marginal epoch error restored feasibility in three cases, including the first.

## Geometry and fit

Write the map from orbital-plane coordinates to sky coordinates as a matrix with rows (A,F) and (B,G). If its singular values are a and a|cos i| with signed determinant a²cos i, then

    (A+G)² + (B−F)² = a²(1+cos i)²
    (A−G)² + (B+F)² = a²(1−cos i)².

Each vanishing left side gives a scaled isometry. The two linear families are G = A, F = −B and G = −A, F = B. They include the zero map as a limiting case. We treat feasibility in either family as failure to exclude a face-on projection. [Geometry.lean](../../formal/astrometry/Geometry.lean) proves the identities from the trace and determinant hypotheses and the norm scaling when a family vanishes. [Guo et al.](https://arxiv.org/abs/2612.01890) examine the propagation of orientation uncertainty near face-on configurations.

For each source we fixed the catalog parallax, period and eccentricity. At each trial epoch we recomputed the orbital basis and refit position, proper motion and linear orbital coefficients to minimize the maximum absolute along-scan residual in units of the reported error. General fits used four orbital columns and each restricted family used two. We used the HiGHS dual simplex solver through SciPy, with a threshold of three reported errors for every row. A minimax fit tests whether a set is empty under an error budget. Its objective does not measure relative likelihood.

## Historical motivating example

For Gaia 407317999522242944, an earlier fixed-shape exclusion and a [face-on fit after visit removal](../../formal/astrometry/face.lean) led us to vary phase instead. Moving periastron seven days earlier, about 0.30% of a cycle, allowed a nonzero face-on projection with unchanged parallax on all 94 observations. The [Lean witness](../../formal/astrometry/phase.lean) checks supplied design enclosures and linear identities. The archived numerical profile gives a worst normalized residual just below 2.999644. At this phase the minimum sum of squared normalized residuals in the tested restricted fit was approximately 220.3. Feasibility barely inside the box is weak evidence about plausibility.

## New sample

We reused the [333 target series](SCANS.md#comparison-design) from the first Gaia DR4 Golden Sample shard. These source IDs exclude the historical example. Of the 333 targets, 118 failed the unrestricted test at nominal phase. Among the remaining 215, 105 already admitted a restricted projection and 110 excluded both. All 110 had a usable marginal epoch uncertainty. The following are the three reversals. Each entry gives the best restricted maximum residual over the two orientations at that epoch.

| Gaia DR4 source | Nominal | Seven days earlier | One marginal error earlier | Error in days |
|---|---:|---:|---:|---:|
| 1670952732150400 | 3.0601 | 3.0394 | 2.9704 | 29.273 |
| 1965175171837184 | 3.0007 | 2.9616 | 2.9695 | 30.265 |
| 2914156785734912 | 3.2367 | 3.0263 | 2.7610 | 22.001 |

All three successful shifts were earlier. The seven-day case began only 0.0007 above the nominal cutoff. The sample results are floating-point diagnostics. These fits need interval verification before any source-specific exclusion is asserted. A failed trial at four chosen offsets says little about intermediate phases. A marginal change in epoch may also be implausible under the joint orbit covariance. Epoch and argument can trade off in nearly circular solutions.

## A separate warning from forecasting

The earlier twelve selected examples illustrate another way to overstate stability. With interleaved folds, 905 of 1,106 test observations shared a visit with training. The median ratio of better baseline RMS to orbital RMS was 18.65 for interleaved observations and 19.67 for interleaved intact visits. It fell to 8.69 for five contiguous time windows and 7.44 for prediction of the final window. Only the last comparison uses exclusively earlier training rows. Each fold refit the orbit and compared it with the better of a five-parameter and a scan-harmonic model. These are archived exploratory scores on selected astrometric examples. The [velocity study](PAPER.md) has a distinct endpoint and cohort.

The practical implication is to report which nuisance parameters were fixed, whether an orientation reappears under perturbation and how the orbit forecast performs on later visits. A joint search over correlated orbital uncertainties would address a wider claim.

Results · Implementation · Replay

Data credit goes to ESA Gaia and DPAC. See the [main manuscript](PAPER.md#evidence-and-credits) for the full acknowledgement.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
