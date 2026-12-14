# Two line masks and two Fourier frequencies

[Decision and evidence](README.md) · Proof source · Numerical prototype

## What is identifiable?

In an ideal experiment, five distinct relative Doppler phases determine all their ratios up to a simultaneous inversion. Four can be ambiguous. This is a statement about a particular pair of Fourier measurements. A richer observation, a template or a prior on the orbit can change the minimum.

Work in log wavelength, where the adopted Doppler model acts by translation. For each visit t measure two normalized, disjoint absorption profiles using fixed line groups. Assume each is the sum of two translated, time-invariant component profiles with constant line weights. A common shift and a common convolution kernel may vary by visit. After Fourier transformation the two-mask vector at harmonic h = 1,2 has the form

    Yₕₜ = gₕₜ ( Aₕ + Bₕ zₜʰ ),       zₜ = exp(i k Δₜ).

Here Δ is the relative displacement, A and B are fixed complex two-vectors, and the nonzero scalar g includes the common translation, convolution and first component motion. The two columns must be linearly independent at **both** frequencies. This is testable in simulations. Near dependence can be fatal in practice. Fixed extraction windows need not commute with translations. A different line-spread kernel for each mask can destroy the factorization. [Fourier disentangling](https://arxiv.org/abs/0909.0172) is an established starting point.

Passing to projective coordinates [Y₁:Y₂] within each harmonic removes the unknown scalar. The resulting observations are Rₜ=M(zₜ) and Sₜ=N(zₜ²) for invertible fractional linear maps. A single frequency leaves a projective ambiguity. Coupling the frequencies through squaring removes almost all of it.

### Five distinct phases

Two fits must satisfy z' = (a+bz)/(c+dz) and (z')² = (s+t z²)/(u+v z²), since each fit has invertible mixing at each harmonic. Cross multiplication gives

    (a+bz)² (u+v z²) − (c+dz)² (s+t z²) = 0.

Five distinct values make this degree-at-most-four polynomial vanish identically. Its odd coefficients give abu=cds and abv=cdt. The second determinant forces ab=cd=0. The first determinant leaves precisely z'=λz or z'=λ/z. Since phases have unit modulus, |λ|=1. This is the algebra proved by **Harmonic.rigidity**. Constructing the two projective maps from physical spectra and interpreting λ are analytic steps outside the proof.

In exact arithmetic one can fit S=F(R), a degree-two rational map, by homogeneous interpolation. Its critical points are M(0) and M(∞) since F=N∘square∘M⁻¹. Sending these to zero and infinity recovers z up to the ambiguity above. The code uses the two roots of the numerator of F′ and declines degenerate affine charts. Its numerical thresholds guard arithmetic. They do not establish statistical reliability.

**Four can fail.** Use the real half-angle chart r=tan(θ/2). At four visits take r=(2,3,4,5) and r'=r−7. Both lists have cross-ratio 4/3. After doubling, r↦2r/(1−r²), both have cross-ratio 192/143. Hence projective changes of coordinates realize the same observations at both frequencies. The first two unit phases have squared chord distances 2/25 and 2/221 respectively. Neither common rotation nor inversion relates the lists. This is an exact counterexample in the free projective coefficient model. It makes no assumption that a particular stellar library contains both mixtures.

**One arbitrary visit.** For two fits discarding q visits each, at least n−2q visits remain common. If at least five of these have distinct projective inputs, the maps agree. With all inputs distinct, 5+2q visits suffice for uniqueness of a surviving rational map. This does not identify missing or corrupted measurements themselves. Nor does it provide stability. The current numerical interpolator uses five anchors without automatic outlier correction. Reserve additional epochs for falsification.

### A strategy for choosing dates

In latent coordinates the cross-multiplied interpolation rows reduce, up to fixed invertible column operations and nonzero row factors, to

    (1, z, z²) ⊗ (1, z²).

There are five distinct monomials from degree zero through four. The absolute determinant after removing the duplicate is ∏ᵢ<ⱼ |zᵢ−zⱼ|. The row norm is √5, so the product cannot exceed 5^(5/2). A rotated set of fifth roots of unity attains equality by orthogonality. This suggests sampling **relative Doppler phase** widely. Equal orbital phase intervals need not produce equal Doppler phase intervals. In particular, observing only two velocity extrema can give only two distinct inputs even with unlimited repeats.

Unknown row gains, noise and mask mixing affect conditioning after transformation. The unscaled volume is a proxy. The paired simulation enumerates all 3,003 five-date subsets of one 15-date menu. Its failure under amplitude mismatch motivates optimizing over plausible amplitudes and measuring the improvement on a new challenge set. Do not tune against the same four scenarios and report the gain as validation.

For a held-out visit, use its first harmonic and predict the second. On four inputs at one frequency one can also check whether the observed cross-ratio is real, since a fractional linear map takes a circle to a circle or line. Repeated inputs, a vanishing determinant or negligible Fourier power call for abstention. A second noncommensurate frequency or external displacement bounds are needed to unwrap phases reliably.

## How far does the principle extend?

**Higher harmonics.** Replace the doubled frequency by m times the first for an integer m≥2. Two admissible fits satisfy A(z)ᵐ=B(zᵐ) for fractional linear A,B. Clearing denominators gives degree at most 2m. Agreement on 2m+1 distinct phases therefore gives a rational identity. The critical points of the left side are the preimages under A of zero and infinity, and those on the right are zero and infinity. Hence A permutes that pair and again gives scaling or inversion. This is a sufficient bound in characteristic zero. The sharp four-point obstruction above is specific to m=2. The higher-order argument is a written extension outside Lean.

**More masks.** At any single frequency the measurement matrix across masks and visits factors through two component vectors, so every three-by-three minor vanishes. This gives a cheap preliminary falsification test. It cannot establish two moving stars. The limb-darkened example below also spans only two basis profiles. Cross-frequency constraints test how the latent coordinates change between measurements. With three or more components the interplay between rank, common translations and component permutations is an open direction.

**Calibration as information.** A known instrumental transfer or an external velocity anchor can remove ambiguity that survives infinitely many additional uncalibrated visits. Compare the price of a calibration exposure against the smallest surviving family of explanations before seeking more epochs.

## A different test using moments

For fixed line-area fraction fⱼ of the second component, let μⱼ and Wⱼ be the centroid and central variance in mask j. These fractions can differ from the fraction of total Gaia light. They are not measured by a catalog velocity or a rotational width. For the following algebra assume finite moments, stable profiles and independent addition of the same instrumental shift and broadening to both masks on each visit.

Write x=μ₁−μ₂ and d=f₂−f₁≠0. Then x is affine in relative displacement with slope −d. Removing any common instrumental variance leaves Wⱼ quadratic in x with coefficient tⱼ=fⱼ(1−fⱼ)/d², by total variance. Thus

    d² [(1+t₂−t₁)²+4t₁] = 1.

If common broadening is unknown that formula cannot be used on individual widths. A third, genuinely independent mask gives a check that cancels it. Fit μ₃−μ₁=c+a x. Then

    Q = W₃−W₁ + a(W₂−W₁) + a(1+a)x²

must be affine in x. The coefficient identities appear as **Observability.mixture** and **third**. They are necessary conditions. Test the same visits for every relation, including uncertainty in x. A third mask synthesized from the other two would be circular.

### How a single star defeats the low-order checks

Consider a nonrotating, radially pulsating disk. The line-of-sight velocity is Vₜ z with z the cosine of the viewing angle. Two idealized linear limb-darkening laws give normalized weights 2z and 3z² on [0,1]. These are the two endpoints of a continuous family. The distribution of z obeys E[z²]=(6/5)E[z]−3/10 throughout the family. Two fixed nodes with sum 6/5 and product 3/10, mixed to the same mean, reproduce those first two moments. See [Nardetto et al.](https://arxiv.org/abs/0804.1321) for the physical setting of projection effects. This toy construction is our calculation.

Even the third order can fail. Use nodes (6±√3)/10 with product 33/100. The mean-matched disk and two-node laws differ by the same variance 3/100 and third cumulant −1/250 for each mask at V=1. A common convolution with a mean-zero two-point variable on (−2±√31)/30 scaled by V realizes both differences. Independent calibration restricting that convolution would remove this particular freedom.

For j=2,3,4 let Dⱼ denote the coefficient of xʲ in the difference of cumulants κⱼ(mask 1)−κⱼ(mask 2). In a translated mixture the highest-degree coefficients come from the Bernoulli component indicator. Fixed intrinsic profiles affect lower powers. Common convolution cancels by cumulant additivity. The Lean proof checks the resulting identities

    D₄ = D₂(1+4D₃−3D₂²),       d²(1+3D₂²−2D₃)=1.

The toy disk gives (13/5, 2, −7206/175) and a fourth-order residual of −10368/875. Exact rational replay verifies these values. A quartic coefficient needs five distinct levels of x even before outlier or noise allowances. Real line wings and truncated windows make fourth moments precarious. Test Fourier recovery first.

**Absolute limitation.** A moving star plus a stationary contaminant and two moving stars with the same relative motion can give identical spectra if arbitrary common shifts are allowed. An independent wavelength reference, sky association, aperture changes or resolved imaging can break that equivalence. A recovered relative motion does not certify a bound binary, masses or a dark companion.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
