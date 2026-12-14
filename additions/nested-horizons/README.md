# Nested Horizons · executable framework

**14 December 2026 · Numerical research software and conditional model**  
[Replay the model](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) · [ArXiv research map](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Sources.md) · [Proof source](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-clock-inverse/NH013_Proof.lean) · [Earlier proposal](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/notes/horizons/README.md)

**What a parent could control.** Suppose a hidden label determines where a fixed amount of orbiting matter will be reconstructed around a black hole. A distant observer measures the same total mass in every case. A clock deep inside the surrounding matter ticks more slowly when the matter is more concentrated. A star passing through the matter changes its angle of closest approach. A star confined to the empty inner region keeps the same angle of advance.

This is a working conditional model. The distribution can also be ordinary matter with no hidden parent. The two interpretations are observationally identical at fixed stress tensor, geometry and initial state. The interpretation as a black-hole encoding is speculative. The model does not place Earth inside the event horizon of Sagittarius A*, infer an external parent from Galactic binding, or derive the Einstein equations from entanglement.

## 1. Run and inspect

Open the [self-contained Python replay](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md). Its single cell includes the parameter sets, solvers, 11 tests and a trajectory sampler. These examples were checked with Python 3.14.3, NumPy 2.4.3 and SciPy 1.17.1. NickPlaysCrypto developed the framework with AI assistance. The findings are conditional and have not undergone peer review.

**Architecture.** Choose a branch, solve its geometry, integrate its clocks, then ask which data can recover the branch.

| Stage | Inputs → outputs | Implementation |
|---|---|---|
| Parent state | Classical label, probability and conserved budget → mass fractions of ordered layers | [simulate](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) |
| Gravitational field | Density and zero radial pressure → enclosed mass, lapse, pressures, horizon and cosmological junction | [Patch](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) |
| Free motion | Two turning radii → one four-momentum along each trajectory, action, frequencies and precession | [Orbit](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) |
| Stored phases | Two frequencies → one logical three-state system → nine physical shares → reconstructed trajectory | [run_clock](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) |
| Observers | Same trajectory → four observer frames, a radial photon at an expanding boundary and an optional satellite clock | [chart and local_child](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) and [Patch](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) |
| Inverse test | Inter-layer clock data → mass fractions → prediction for a separate eccentric orbit | [inverse and predict](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) |

Within the spherical model the layers can be arbitrarily numerous subject to the stated guards. Each sector describes an alternative world with the same central and total mass. A sector is conserved during a run. In algebraic terms take a direct sum of logical matrix algebras, with the label in the center, following the distinction in [Harlow, pp. 21–25](https://arxiv.org/pdf/1607.03901#page=21). Solve each classical sector separately. Average scalar predictions with its probabilities only after evolution. This avoids feeding a coherent superposition or an averaged metric into a nonlinear classical field equation.

The physical hypothesis enters through the map from each parent label to its layer weights. That table is supplied. Frequencies, delays, pressures and pericenter angles are computed from it. This leaves a concrete problem for a microscopic theory to solve. It must predict the allocation or a measurable correlation independently of the orbit data. An unconstrained table can always be replaced by an ordinary choice of matter profile.

## 2. Parameters and assumptions

Use $M_0$ for the central mass. The internal units are $r_g=GM_0/c^2$, $t_g=GM_0/c^3$ and $M_0$. In these units $G=c=M_0=1$. Time outputs marked seconds use $t_g$. Positions are areal radii or the equatorial projection $(r\cos\phi,r\sin\phi)$, with no conversion to a telescope image.

| JSON parameter | Meaning and origin |
|---|---|
| `central_solar` | 4,297,000 in the [GRAVITY mass-scale example](https://arxiv.org/abs/2112.07478). The compact sandbox uses 10. |
| `environment_solar` | A fixed additional gravitational mass, 600 or 1 solar mass. The former is a synthetic scale motivated by the [roughly 1,200 solar mass 1σ upper limit](https://arxiv.org/pdf/2409.12261#page=6) for specified Galactic profiles. That limit does not transfer as a likelihood to these layers. The latter deliberately amplifies the effect. |
| `layers` | Ordered disjoint inner and outer radii and envelope slope $\gamma$. The Galactic 7/4 scale comes from the [relaxed single-mass stellar cusp](https://arxiv.org/pdf/astro-ph/0605070#page=33). Endpoints, smooth tapers and compact slopes are illustrative. |
| `sectors` | Nonnegative layer fractions summing to one in each sector. Sector probabilities also sum to one. These are scenario weights with no empirical posterior interpretation. |
| `h0_km_s_mpc`, `omega_m` | Flat dust plus Λ reference using [Planck](https://arxiv.org/pdf/1807.06209#page=1) values 67.4 and 0.315. The inferred vacuum fraction is $1-\Omega_m$. |
| `scale_at_crossing` | Value of the cosmic scale factor at boundary reception, today normalized to one. Different values compare boundary epochs. |
| `circular_radii`, `orbits` | Radii for circular probes and pairs of physically ordered turning radii for eccentric probes. The chosen Galactic crossing pair is S2-like. This is no fit to S2. |
| `clock_orbit`, `phase_at_periods`, `retained` | Orbit encoded, sampled fraction of its first radial period and zero-indexed shares surviving a known erasure. The phase input specifies a time within each orbit, so it need not be the same number of seconds in every sector. |
| `satellite` | Optional small black hole of given solar mass on a circular parent orbit with a local vacuum test orbit in its own gravitational radii. Only leading-order time transport is used. |

### Field equations

Let $\lambda=\Lambda r_g^2/3=(H_0t_g)^2(1-\Omega_m)$ with $H_0$ in inverse seconds. Write $x=m(r)/r$, $y=\lambda r^2$, $F=1-2x-y$, $A=F e^{2\eta}$. Inside the matching surface the metric and source are

$$
ds^2=-A\,dt^2+F^{-1}dr^2+r^2d\Omega^2,\qquad
T^{\hat a}{}_{\hat b}=\mathrm{diag}(-\rho,0,p_t,p_t).
$$

This is the static Einstein-cluster idealization, an angularly balanced population of circular orbits. See [Hassanabadi and Zare, Eq. 4.11](https://arxiv.org/pdf/2611.08145#page=5) and [Toshmatov, Rahimov and Stuchlík, 10 December 2026](https://arxiv.org/abs/2612.16367). The multi-layer extension, taper and conditional label map are modeling choices here.

For the interval $[a_i,b_i]$ set $s=(r-a_i)/(b_i-a_i)$. Give layer $i$ an increment $\Delta m_i=w_i M_{\rm env}/M_0$. Normalize $dm_i/ds$ to integrate to $\Delta m_i$ using a kernel proportional to $(r/a_i)^{2-\gamma_i}s^2(1-s)^2$ inside and zero elsewhere. Both density and first derivative vanish at each edge. The mass $m=1+\sum_i m_i(<r)$ is a metric mass function with Λ accounted for separately. No independent layer contribution is added to it a second time.

With $\Phi=\log(A)/2$, the time and radial Einstein components and radial stress conservation give

$$
m'=4\pi r^2\rho,\qquad
r\Phi'=\frac{x-y}{F},\qquad
\eta'=\frac{m'}{rF},\qquad
p_t=\frac{\rho}{2}\frac{x-y}{F}.
$$

The outer vacuum fixes $\eta=0$. Integrating inward gives a nonpositive $\eta$ with constant values in gaps. Smooth join conditions need no surface mass. The code solves both first-order equations and checks all three independent orthonormal Einstein components by finite differences, including the angular equation. Here the extra stress and clock rate have explicit equations.

The inner vacuum root solves $1-2/r-\lambda r^2=0$ on $[2,3]$. The static solver works outside that root. Interpreting it as the future black-hole horizon uses the ingoing continuation. The global causal structure of a putative parent remains unspecified.

## 3. Five checkable relations

**1–2. Clock ordering.** Compare two sectors at fixed central and total mass, matching time and Λ. At a common radius let $x_a=m_a/r$, $x_b=m_b/r$. Subtract the radial equations,

$$
r(\Phi_a'-\Phi_b')=
\frac{(x_a-x_b)(1-3y)}{F_a F_b}.
$$

If the first sector encloses at least as much mass at every radius, strictly more on an interval, the right side is nonnegative and sometimes positive in our domain. Integrate from the inner gap to the common exterior, where the difference vanishes. Thus $\Phi_a<\Phi_b$ in the gap. A deeper concentration slows a clock in that gap relative to the common exterior. The calculation uses static or circular clocks at the same gap radius. A crossing orbit need not follow any universal ordering. [gap_comparison](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) checks this integral independently against the sum of the layer time delays.

**3. Invert a clock.** On a circular timelike geodesic let $W=r^2(d\phi/dt)^2$ and $Z=(d\tau/dt)^2$. The radial equation gives $W=rA'/2=e^{2\eta}(x-y)$ and normalization gives $Z=A-W=e^{2\eta}(1-3x)$. Therefore

$$
x=\frac{W+y Z}{Z+3W}
=\frac{U+y}{1+3U},\qquad U=r^2(d\phi/d\tau)^2.
$$

The unknown clock normalization cancels. One calibrated proper angular rate at known radius in each of $n-1$ separating gaps determines the $n$ layer masses by successive differences when the total is known. This ideal inverse needs areal radii, orientation, a proper clock and known Λ. It becomes sensitive to observational errors when subtracting two nearly equal masses.

The squared radial-to-azimuthal frequency ratio from the linearized radial geodesic equation becomes

$$
\frac{\kappa^2}{\Omega^2}=4(1-3x)+2m'+F\,\frac{m'-3x}{x-y}.
$$

For $\lambda=0$ this reduces to $1-6x+m'/x$. The solver requires $x>y$, $3x<1$ and positive squared ratio on probes. On a layer $[a,b]$ it uses the conservative sufficient condition $4\lambda b^3<1-6m_{\rm tot}/a$. Multiplying the vacuum part by $1-y/x$ gives $1-6x+15y-4y/x$, positive under that bound. The $m'$ contribution is nonnegative. This is circular test-particle stability. Stability of the collective matter, perturbations and long-term formation require separate analysis.

**4. What a gap orbit misses.** With fixed turning radii wholly inside the first gap, changing sector rescales $A$ by $c^2$ and conserved energy by $c>0$. The factor $E^2/A$ stays fixed. Proper-time motion and azimuth per radial cycle are identical. The outer coordinate period scales as $1/c$. In the same gap the photon sphere remains at $r=3$ and its critical impact parameter is $b_*=3\sqrt3\,e^{-\eta}/\sqrt{1-27\lambda}$. Thus $\Omega b_*$ also hides this rescaling. This impact parameter is a constant-of-motion ratio in the outer time convention, distinct from an observed shadow diameter.

**5. An expanding receiver.** The exterior vacuum collar matches a spatially flat dust plus Λ universe at an expanding comoving sphere. With $h_0=H_0t_g$, $m_t=1+M_{\rm env}/M_0$, cosmic scale $a$ and proper boundary speed $V=dR_b/d\tau_b$,

$$
R_b=a\left(\frac{2m_t}{h_0^2\Omega_m}\right)^{1/3},\quad
V=h_0R_b\sqrt{\Omega_m/a^3+1-\Omega_m},\quad
V^2=1-F(R_b).
$$

These are the mass and velocity conditions in the [Einstein–Straus construction](https://arxiv.org/pdf/1508.07903#page=22). The geodesic boundary has $dt/d\tau_b=1/F_b$. For an outgoing zero-angular-momentum photon, contraction with the boundary velocity gives the factor $(1-V)/(1-V^2)=1/(1+V)$. Relative to a circular emitter the received-to-emitted frequency is $\sqrt Z/(1+V)$. The code specifies the crossing epoch, with no ray travel-time reconstruction to Earth. A subsequent comoving FLRW segment would multiply by $a_b/a_{\rm obs}$. Changing the epoch leaves the static orbit unchanged at fixed Λ and mass. Expansion affects reception. A time-dependent dark-energy stress would require new matching equations, as distinct from changing a number in this solution.

[The five Lean lemmas](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-clock-inverse/NH013_Proof.lean) verify the difference kernel, its sign, the rational inverse, the gap energy cancellation and the outgoing factor. The five abstract statements passed Lean 4.33.1 with Mathlib revision `0df444a360ea`, SafeVerify and nanoda. The reported axiom set was propext, Classical.choice and Quot.sound. This is a separate check from the archive’s original Lean build list. The field equations, integral argument, causal interpretation and observable assumptions above are written derivations outside Lean.

## 4. One vector and a reversible phase map

For a body of rest mass $\mu$ the momentum is $p^\alpha=\mu u^\alpha$. Its norm is $-\mu^2$ in these units. An observer $U$ measures energy $-p\cdot U$. This framework treats the test body as massive and effectively pointlike. Its mass cancels from the geodesic equation. The surrounding matter has an independent stress tensor.

Use the equatorial integrals $E=A\,dt/d\tau$ and $L=r^2d\phi/d\tau$ per unit rest mass. The two turning radii fix them by solving $E^2=A(1+L^2/r^2)$ at both ends. Then

$$
\dot r^2=F(E^2/A-1-L^2/r^2),\quad
J_r=\frac{1}{\pi}\int_{r_p}^{r_a}\sqrt{(E^2/A-1-L^2/r^2)/F}\,dr .
$$

[Orbit](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) uses a cosine substitution and Gaussian quadrature split at layer edges. It computes the proper period, coordinate period $T$, total azimuth $\Psi$ and action. A second-order geodesic evolution finds the next pericenter from a velocity crossing independently. Positive angular momentum chooses one handedness. This integrable limit admits phase frequencies $\Omega_r=2\pi/T$ and $\Omega_\phi=\Psi/T$. The [action approach for Kerr](https://arxiv.org/pdf/2304.06066#page=3) illustrates how additional frequencies enter when spherical symmetry is removed.

**Information storage.** The two angles $\theta_r,\theta_\phi$ become relative phases in $(1,e^{i\theta_r},e^{i\theta_\phi})/\sqrt3$. Apply the [two-of-three code](https://arxiv.org/pdf/quant-ph/9901025#page=1) twice as in the [replay](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md). On each branch a four-leaf diagonal generator uses $s=x_{11}-x_{10}-x_{01}+x_{00}$ modulo three to select energies $(0,-\Omega_r,-\Omega_\phi)$ with $\hbar=1$. A common energy offset is irrelevant. These are clock generator values, independent of the particle rest mass.

The simulation evolves the encoded words, then erases selected leaves. It inverts two retained pairs and the root, tracing out the remaining degrees of freedom. The recovered density matrix determines both phases through its coherences. Given a phase fraction $s=\theta_r/(2\pi)\bmod 1$, the radial solution supplies $r(sT)$ and the periodic correction $\phi(sT)-s\Psi$. Add the correction to $\theta_\phi$ to recover a point on the trajectory. The orbit parameters and one-period map are side information. Phase readout assumes exact density matrix access, beyond what a single quantum measurement supplies. This works in simulation without a microscopic holographic dictionary.

**Frames.** To compare radial expansion and infall, set $dt=dT+u\,dr/\sqrt{AF}$ for a signed, time-independent tilt $|u|<1$. The same metric has form

$$
ds^2=-N^2dT^2+h(dr-vdT)^2+r^2d\Omega^2,\qquad
h=(1-u^2)/F,\quad N=\sqrt{A/(1-u^2)},\quad v=Nu/\sqrt h .
$$

Choose zero tilt, $\pm\sqrt{1-F}$ or the smooth sign change in [chart and local_child](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md). The latter goes from infall near the hole to the outward comoving speed at the specified boundary. Since $1-F>0$, a continuous sign reversal forces a point with $u=0$ and $h=1/F>1$. Flat slices cannot do this throughout. See [Volovik](https://arxiv.org/abs/2209.02698) for a related de Sitter construction. Our interpolation is a coordinate choice with a generally accelerated family of observers. In each frame the locally measured components change, while the norm and $E=Np^{\hat0}/\mu+vp^{\hat r}/\mu$ agree. The spatial flow's direction cannot by itself explain an orbital deflection.

**Nested companion.** In the Galactic example a 10-solar-mass test black hole goes around the parent at $15{,}000\,r_g$ in an empty gap. A smaller test particle orbits it between 8 and 14 of its own gravitational radii. In a local freely falling approximation convert its local radial period to parent coordinate time by dividing by the satellite's $d\tau/dt$. The apocenter is about $2.36\times10^{-7}$ of the estimated Hill radius. The optional child is neglected in the background mass at test order. Its local vacuum orbit and the parent metric are not an exact two-center solution. Modeling an actual binary signal would require [Doppler effects and precession](https://arxiv.org/abs/2310.16799), tidal perturbations, self-force and dissipation. [Magnetic tidal resonances](https://arxiv.org/abs/2510.24897) can matter outside this limit.

## 5. Results and possible falsification

**Galactic-scale example.** All three profiles have the same outer mass, matching radius of about 29.56 kpc and boundary speed $6.646\times10^{-6}c$ at $a=1$. This excised sphere is an idealized dust replacement. It omits the full Galactic stellar and dark halo budget. It is neither the Galactic halo radius nor the radius of a horizon.

| Mass in inner layer | Deep clock change relative to outer-only sector | Crossing advance per radial cycle |
|---:|---:|---:|
| 0 solar masses | 0 | 11.8720 arcmin |
| 300 solar masses | −5.487 parts per billion | 11.6007 arcmin |
| 600 solar masses | −10.974 parts per billion | 11.3294 arcmin |

The difference of 32.56 arcseconds is an in-plane angle, distinct from an angular position on the sky. The inner gap orbit keeps its pericenter advance across all three cases. The chosen profiles, radii and reference clock are synthetic. The differences could be caused by ordinary matter.

**Information recovered and lost.** [inverse and predict](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Replay.md) hides allocations $(0.37,0.63)$ and $(0.13,0.58,0.29)$. The noiseless proper angular rates in the separating gaps recover all fractions to within $5\times10^{-14}$ and predict the separately calculated crossing angle within $3\times10^{-11}$ radians. Both sides use the same model class. These are consistency checks with no real-data validation.

One inner clock alone cannot identify three layer masses at fixed total. In the compact case, putting all mass in the middle layer and putting 26.6005% in the inner layer with the rest in the outer layer can give the same inner clock to numerical precision. The two crossing angles differ by **0.05448 radians, about 3.12 degrees**. Their cumulative profiles cross, so the ordering result in §3 does not apply.

**Checks and limits.** Eleven tests include both presets, the exact Schwarzschild eccentric integral, orbital turning events, alternate quadrature order, numerical Einstein components, all 512 erasure masks, inverse reconstruction and invalid inputs. The component diagnostic samples nine points per layer and reports maxima of $r^2$ times the field-equation residual divided by $m/r$. It is a numerical check, with no certified continuum error bound. The orbit error summary is the maximum of three relative errors and one absolute azimuth error in radians. In the stored runs the maximum is below $5\times10^{-9}$. The conservative support limits deliberately exclude plunges, unstable test orbits, ultracompact matter and separatrix studies.

**Decisive next test.** Determine layer positions and masses independently, specify a clock, propagate rays to an actual observer, and predict a passage excluded from calibration. A discrepancy could reject the spherical matter model. To test a hidden parent specifically, derive a restriction on the mass fractions or a second observable that ordinary gravity with the same visible inputs lacks. Without such a distinction the parent interpretation remains unidentifiable. The alternative bounce and evolving dark-energy models in the [arXiv notes](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Sources.md) require new junction conditions and are outside this implementation.
