# A three-point check of the energy screen

Select one level at each path entry, allowing band switches. A candidate of full width at most 50 meV and midpoint within 50 meV of the Fermi reference must have an available level within 75 meV of that reference at every point. The saved Ca₂Pd₃Ge pilot fails that preliminary test.

## Sensitivity to a shifted reference

Allow a rigid reference shift of up to 272.114 meV in either direction. This makes the allowed center range ±322.114 meV. The table gives the levels on either side of three gaps after flooring to integer microelectronvolts, with the original reference at zero.

| Path index | Lower level | Upper level |
| --- | ---: | ---: |
| 1 | −592921 | 719584 |
| 3 | −1576686 | 268483 |
| 2 | −225739 | 1107862 |

A proposed full width of 861.402 meV has half-width 430701 microelectronvolts. Flooring both the center and a level preserves a distance bound that is an integer. For gap edges L and U the floored center c must satisfy c ≤ L + 430701 or c ≥ U − 430701.

Even enlarging the integer range to ±322115, index 3 forces c ≥ −162218. Index 1 then forces c ≥ 288883, whereas index 2 forces c ≤ 204962. EnergyGap.lean verifies the contradiction. The extraction of these gaps, the full path search and any interpretation of the pilot remain numerical. A shift of the reference does not recompute the electronic structure.
