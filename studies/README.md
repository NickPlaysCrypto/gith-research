# How many changed observations would erase the difference?

[Research archive](../README.md) · [Raw counts](counts.json) · [Input file hashes](input-digests.json) · [Lean statements](../formal/additional/Contrasts.lean)

In the first CHIME partition, 17 out of 461 narrow-span sources repeated within a year, compared with 10 out of 942 wider sources. Remove twelve successes from the first group and the inequality still holds. Remove thirteen and it reverses. A change affecting the denominator asks a different question.

All eight comparisons below retained their direction in a second partition. Partition membership used the first bit of SHA-256 of the study identity. We chose the direction on the first partition. These are exploratory internal checks. The comparisons reuse observations. They do not establish a mechanism, significance, or independent replication.

| Comparison | First partition | Radius | Second partition | Radius |
| --- | --- | ---: | --- | ---: |
| SWOT within 25 cm, full vs partial coverage | 2509/3498 vs 2535/3715 | 122 | 2667/3715 vs 2324/3569 | 238 |
| SWOT within 25 cm, good quality flag vs other | 3093/3798 vs 1951/3415 | 830 | 2846/3726 vs 2145/3558 | 572 |
| MassBank peak 17.026549 Da below precursor, nitrogen vs none | 6/192 vs 0/78 | 2 | 9/192 vs 0/95 | 4 |
| MassBank peak 18.010565 Da below precursor, oxygen vs none | 34/238 vs 0/32 | 4 | 44/253 vs 0/34 | 5 |
| More bird species detected, first vs last 25 stops | 494/1011 vs 482/1011 | 11 | 503/983 vs 444/983 | 58 |
| CHIME repeat within 365 days, span below 200 MHz vs wider | 17/461 vs 10/942 | 12 | 23/466 vs 15/898 | 15 |
| CHIME repeat, exposure at least 100 h | 14/267 vs 7/608 | 10 | 13/270 vs 9/579 | 8 |
| CHIME repeat, exposure below 100 h | 3/194 vs 3/334 | 1 | 10/196 vs 6/319 | 6 |

## Arithmetic

For a/b > c/d let x reduce the first numerator and y increase the second. The signed cross-product gap falls by dx + by. With x + y ≤ k the loss is at most k max(b,d). The radius is the largest k preserving a strict inequality. Each Lean theorem also supplies a feasible way to reach a tie or reversal at k+1. [Python](../checks.py) separately tests both endpoints of the feasible interval at k and k+1 using rational arithmetic.

## Measurements and limits

- [Harlan et al., USGS SWOT and gauge data](https://doi.org/10.5066/P1FE9W9E). Split by lake. Among 39,206 version D events, 14,497 had a unique numeric reference. In 350 of the 1,658 two-reference cases the choice changed the inclusive 25 cm decision. Missing data and station geometry can bias the result.
- [MassBank consortium, 2026.11](https://github.com/MassBank/MassBank-data/tree/2026.11). Only CC0 protonated MS2 records. Check precursor consistency at 10 ppm, retain one spectrum per canonical structure and split by connectivity. Peaks must lie within 0.02 Da and above 1% of the base peak. The 557 retained spectra reflect instrument and collision-energy selection. A peak offset alone does not identify a loss mechanism.
- [Ziolkowski et al., USGS Breeding Bird Survey](https://doi.org/10.5066/P144YU3S). Match 2024 and 2025 standard quality-approved runs by route and observer. Sum annual detected richness in each half of 50 stops. Split by route. The 1,994 route pairs include 71 ties. Time of day and habitat may explain the direction.
- [CHIME/FRB Catalog 2](https://chime-frb.ca/catalogs/catalog2). Use the first qualifying burst in each apparent source with at least a year of follow-up, excluding flagged and sidelobe events. Split by source. Of 2,767 eligible groups, 65 repeated. Catalog coverage, retrospective grouping and beam effects affect both strata.

The release contains aggregate counts. The checks start at these numbers. Repeating the original selection requires the cited data and the original processing choices.
