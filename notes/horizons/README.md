# Nested horizons

**A speculative model of information, expansion and orbits** · 14 December 2026 · Physics Lab

Imagine a counter inside a black hole. It never goes backwards. Each time it advances by one particular amount, a star appears at the same position in our sky. The counter has moved on even though the star has returned. A second counter with a slightly different period can make the point of closest approach shift on each pass.

This model gives that picture a precise meaning. **A black hole can play two roles in the proposal.** It has an ordinary gravitational mass in the world we observe. It also labels a hypothetical state from which an entire region can be reconstructed. Only the first role has observational support. The second needs a physical law for how the state is stored and read.

[Run the model](model.py) · [Numerical results](results.json) · [Four checked calculus results](../../formal/horizons/NH001_Proof.lean) · [Source register](sources.json)

## 1. Which black hole are we inside?

Start with a hypothetical parent black hole $B_0$ in a larger spacetime. Take its internal state to describe our expanding universe. Within that description, choose one register for the Milky Way, associated by hypothesis with Sagittarius A*. Give a stellar black hole in a stable hierarchical system a smaller register inside it. Each register has its own state and a rule for reconstructing its contents.

| Level | What the observer sees | What the hypothesis adds |
|---|---|---|
| Parent $B_0$ | A nearly homogeneous expanding background on large scales | An external parent whose state encodes the observable region |
| Galactic register | Stars, gas, a dark halo in the reference model and the compact mass Sgr A* | One shared description for those degrees of freedom |
| Stellar register | A stellar black hole orbiting in the galaxy and a companion bound to it | A subsystem of the Galactic description |
| Local observer | Earth bound mainly to the Sun, the Solar System bound to the Galaxy | A location in the decoded Galactic state, with no intervening stellar black hole required |

A register is an information subsystem. An event horizon is a causal boundary. The proposal uses **different spaces** for the hidden encoding and its astronomical image. It supplies no means for signals to leave an ordinary horizon. If “inside” means inside the observed black hole's horizon in our own spacetime, the Galactic version fails.

Using the [GRAVITY multi-star fit, p. 5](https://arxiv.org/pdf/2112.07478#page=5), $M_\bullet=4.297\times10^6 M_\odot$ and $R_0=8,277$ pc. The nonrotating length scale $r_s=2GM_\bullet/c^2$ is 0.08483 AU. We are **20.1 billion** such radii away. Spin corrections cannot remove that gap. At the Sun, Sgr A* alone would give a circular speed of 1.49 km/s and an escape speed of 2.11 km/s. The [measured Galactic circular speed](https://arxiv.org/pdf/1810.09466#page=6) is about 229 km/s. The central point mass supplies roughly **0.0043%** of the required inward acceleration there. The orbit is about the Galactic center in the combined Galactic field.

Use gravitational binding to place stable subsystems in the hierarchy. Require the smaller system to remain bound against the environment's tides. In the circular restricted approximation a companion orbit should lie well inside $R(m/3M)^{1/3}$, the Hill radius. Distance alone does not select a parent. For comparable companions use a common barycenter. Keep an unbound object or an ambiguous association at the enclosing level. This is a finite, fixed tree. Mergers, changing memberships, galaxies with no identified central hole and the origin of $B_0$ remain open.

## 2. What does projection mean?

A minimal version uses a hidden label $z_p$ and an advancing coordinate $u_p$ per parent. A fixed decoder reads $z_p$ into local labels and child labels, then reads those recursively. The time coordinate is supplied separately. For independent alternatives, lossless storage requires

$$
D_p \ \ge\ D_{\rm local}\prod_j D_j ,
$$

where $D$ counts distinguishable states. This follows by counting combinations. If one additionally assumes the [black-hole entropy scale](https://arxiv.org/abs/hep-th/0203101) as a storage ceiling, $\ln D_p\le A_p/(4\ell_P^2)$ in natural units of entropy. Under the stronger assumption that every nonrotating child can independently fill its own area budget, the parent needs $M_p^2\ge\sum_j M_j^2$ even before local information. This is a conditional constraint on the proposal. Correlated registers can invalidate the independence premise.

**A working miniature.** In [decode_tree](model.py), three bits specify the wide orbit's sense of rotation, an inner orbit's sense of rotation and one of two starting phases. The first bit lives at the Galactic level and the other two form a stellar subsystem. The masses and orbital shapes are fixed in the decoder. A synthetic 10-solar-mass black hole and a one-solar-mass companion orbit one another at a semimajor axis of 1 AU. Their barycenter orbits the central mass at 20,000 AU. The approximate Hill radius at outer pericenter is 171 AU. The two nested Kepler motions omit perturbations.

The eight states produce **only two different position snapshots** at the chosen starting instant. Keep velocities and all eight states can be distinguished. One day later even the positions separate. A decoder storing only the first picture loses information needed for future motion. This is why a direction bit matters.

The output is a set of masses, positions and velocities. In a local inertial approximation they define a mass density and current

$$
\rho(\mathbf x,t)=\sum_i m_i W(\mathbf x-\mathbf r_i),\qquad
\mathbf j(\mathbf x,t)=\sum_i m_i\dot{\mathbf r}_i W(\mathbf x-\mathbf r_i),
$$

with a fixed smooth normalized spatial kernel $W$. They satisfy $\partial_t\rho+\nabla\cdot\mathbf j=0$ by differentiation. Count each physical component once. The register containing a binary adds no second copy of the binary mass. The black hole's ordinary mass is one component. The information label itself contributes no extra source. The decoder takes masses as inputs. Identifying the sum of the galaxy's rest energies with the measured $M_\bullet c^2$ would fail the Galactic mass budget.

For a universe containing radiation and fields the missing step is a map $D[z,u]\mapsto(g_{\mu\nu},T_{\mu\nu},\text{matter fields})$ satisfying local causal dynamics, $\nabla_\mu T^{\mu\nu}=0$ and a specified gravitational field equation. The background below borrows Einstein gravity. The code implements only the point-mass sector. It supplies neither a quantum theory of the interior nor a mechanism that creates particle masses. A finite label with an externally supplied continuous clock and decoder is far short of encoding a whole universe.

### The expanding background

At late times take a spatially flat homogeneous reference universe with metric $ds^2=-c^2dt^2+a(t)^2 d\mathbf x^2$, $a(0)=1$ today. Set

$$
H^2=H_0^2[\Omega_m a^{-3}+1-\Omega_m],\qquad
H_0=67.4\ {\rm km\,s^{-1}\,Mpc^{-1}},\quad\Omega_m=0.315 .
$$

These are [Planck base ΛCDM inputs](https://arxiv.org/pdf/1807.06209#page=62). The matter-plus-Λ approximation omits radiation and cannot address the earliest universe or a bounce. It gives the usual background redshift $1+z=1/a_{\rm emit}$ for light received today by a comoving observer.

There is a tempting identity. Within $R=c/H$, the flat Friedmann mass-equivalent density $3H^2/(8\pi G)$ gives $2GM(R)/c^2=R$. Today that is 4.45 Gpc and $4.65\times10^{22}M_\odot$. It follows algebraically from the background equation. It does **not** identify a parent. Future radial light rays in this metric obey $dR/dt=HR\pm c$. Just outside that radius both increase their areal radius. In a future-trapped Schwarzschild interior both decrease it. The signs are opposite. See [cosmological horizons](https://arxiv.org/abs/1106.4427). Embedding the expanding region in some *other* spacetime would require a specific junction or quantum transition.

## 3. How does a straight advance look like an orbit?

Give the parent a length $r_{s,p}$ and an internal scale $B_p$. Write

$$
u_p=\ln(B_p/B_{p,0})=\frac{c}{r_{s,p}}s(t),\qquad
\ell=\ell_0+\frac{n r_{s,p}}{c}u_p,\qquad n=\sqrt{\frac{G M_{\rm pair}}{b^3}}.
$$

$s$ is an elapsed time in seconds, $b$ the semimajor axis, $\ell$ the unwrapped mean anomaly. Start with $s=t$. The hidden scale may increase extremely quickly. One unit of $u_p$ then takes 42.3 seconds for the Galactic example. This is a choice of units for a hypothetical clock. There is no physical local expansion at that rate in the model.

The projection solves a single increasing equation for eccentric anomaly $E$, then returns relative position in a fixed orbital plane with orthonormal axes $\hat p,\hat q$ and handedness $\sigma=\pm1$.

$$
E-e\sin E=\ell,\qquad
\mathbf r=b[(\cos E-e)\hat p+\sigma\sqrt{1-e^2}\sin E\,\hat q].
$$

The inverse exists for $0\le e<1$ because $1-e\cos E>0$. The output repeats when $\ell$ advances by $2\pi$. For $e=0$ this is a circle. For $e>0$ it is an ellipse traversed faster near the focus. With $s=t$ the velocity follows from $\dot E=n/(1-e\cos E)$ and the acceleration is $-GM_{\rm pair}\mathbf r/r^3$. Paired mass fractions place the two bodies on opposite sides of their barycenter. A rigid rotation puts the plane anywhere in 3D.

**What is real in this picture?** An orbit never returns to the same spacetime event. An observer still measures changing separation vectors, Doppler velocities and angular momentum. Calling them projections gives an alternative description of those measurements. The hidden coordinate does not have to circle anything.

**What is put in by hand?** Substitute $u_p$ into $\ell$. The parent radius cancels exactly, leaving $\ell=\ell_0+ns$. Changing the parent mass by a factor of 429,700 at fixed pair parameters produces the same orbit. Kepler's law and the orientation are supplied to the decoder. The circle alone contains no evidence for a black hole. Any physical theory of the parent must fix the decoding law independently.

### The stretch test

In a fixed plane set $X=S(t)x$ and $Y=S(t)y$. Differentiating gives

$$
X\dot Y-Y\dot X=S^2(x\dot y-y\dot x).
$$

All $\dot S$ terms cancel. A purely radial motion stays radial even if expansion is arbitrarily fast. Applied in each coordinate plane this also holds in 3D. A mechanism that turns a line into an orbit must supply more structure, here the periodic map and its orientation. The [Lean proof](../../formal/horizons/NH001_Proof.lean) covers the planar identity and its zero case for arbitrary differentiable real functions.

Speed and energy have different units. Two useful comparisons are $H_0R/v$ and the ratio of idealized cosmic tidal acceleration to orbital acceleration, $|(\ddot a/a)R|/(v^2/R)$. In the reference background $\ddot a/a=(1-3\Omega_m/2)H_0^2$ today. The [weak-field approximation, Eqs. 12a–b](https://arxiv.org/pdf/0810.2712#page=8) preserves angular momentum.

| Scale | $H_0R$ as a reference | Circular speed | Ratio of speeds | Tidal ratio |
|---|---:|---:|---:|---:|
| Earth at 1 AU | 0.327 µm/s | 29.8 km/s | $1.10\times10^{-11}$ | $6.35\times10^{-23}$ |
| Solar neighborhood | 0.558 km/s | 229 km/s | 0.00244 | $3.13\times10^{-6}$ |

Neither row assumes bound rulers follow the Hubble flow. The second tidal comparison uses the Galactic acceleration as a scale, outside the ideal isolated two-body problem.

### A single repeating image fails for S2

Using the internally consistent [GRAVITY 2020 fit, Table E.1](https://arxiv.org/pdf/2004.07187#page=13) gives $b=1,031.32$ AU, $e=0.884649$, an approximate period of 16.045 years and pericenter at 1,414 Schwarzschild radii. The Newtonian projection closes exactly. The observed orbit precesses. The leading Schwarzschild correction $3\pi r_s/[b(1-e^2)]$ gives **12.16 arcminutes per radial period**. A decoder can rotate the apsidal direction by that amount each cycle, or use separate radial and angular frequencies. That extension imports GR. It cannot be counted as a successful new prediction. The program computes the correction separately from the Kepler trajectory.

## 4. Can expansion actually run the clock?

Here is one extra law with an observable consequence. Because no response law was specified, test the simplest linear mixture. Let $F_f=ds_f/dt$ be the orbital clock rate. Define a separate rate $F_g$ for the reference clock, both equal to one today.

$$
s_f(t)=(1-f)t+\frac{f}{H_0}\ln a(t),\qquad
F_f=1+f(H/H_0-1).
$$

At $f=1$, each increment of log cosmic scale generates the same amount of orbital phase. At $f=0$ the internal clock is independent of cosmic expansion. At every $f$ the orbital period **today** agrees by construction. Its change is the test.

The instantaneous period in reference-clock units scales as $P_{\rm read}/P_0=F_g/F_f$. The quotient rule at normalization gives $\dot F_g-\dot F_f$. The [other two Lean results](../../formal/horizons/NH001_Proof.lean) verify this derivative and the equal-drift cancellation. If both clocks track identically the ratio stays one wherever defined. A universal rescaling is unobservable in this comparison.

Differentiating the assumed Friedmann law gives $\dot H_0=-3\Omega_m H_0^2/2$. The additional period derivative today is therefore

$$
\frac{\Delta\dot P}{P}=\frac32\Omega_m H_0(f-g).
$$

This is an extra physical assumption if reference clocks are unaffected. In ordinary $t$ coordinates the decoded Kepler acceleration becomes $-GM_{\rm pair} F_f^2\mathbf r/r^3+(\dot F_f/F_f)\mathbf v$. The second term changes angular momentum. A physical theory would have to identify the recipient of that exchange. It is different from the standard radial cosmological tide.

### Compare one binary clock

[Zhu et al., Table 1 and Eq. 4](https://arxiv.org/pdf/1802.09206#page=4) give PSR J1713+0747 an orbital period of 67.8251299228 days. They remove proper-motion and Galactic-acceleration effects. Use their quoted residual and add the paper's small quadrupole term to the model.

| Quantity | Period change in picoseconds per second |
|---|---:|
| Published residual | $+0.030\pm0.150$ |
| GR contribution | $-0.000006$ |
| Additional drift if $f=1,g=0$ | $+6.048$ |
| Additional drift if $f=g$ | $0$ |

With unchanged timing corrections and no compensating effect, full differential tracking misses by **40.1 quoted error widths**. Even an illustrative range $H_0=60$–80 and $\Omega_m=0.25$–0.40 gives 4.27–9.12 ps/s. Requiring the total to lie within two quoted errors gives $-0.0446\le f-g\le0.0546$. This is a sensitivity calculation using published inputs. It is neither a fresh statistical significance nor a model-independent bound. If the coupling changes propagation, spin, Galactic acceleration, mass inference or atomic standards, one must refit the arrival times. If it applies only to near-hole orbits the binary test does not apply.

## 5. What remains open?

The surviving construction is a way to encode known motion. The decisive gap is the exact cancellation of the parent scale. A useful next target is a decoder that **predicts the relative rates of two clocks from the parent state** without fitting their measured rates. For two stellar orbits about one black hole, derive the ratio of azimuthal to radial frequency as a function of orbital size and eccentricity, include spin and extended mass, freeze the rule, then withhold later spectra and sky positions. Compare to GR using the same nuisance parameters. A decoder free to assign one phase function to each object can reproduce any trajectory and explains none of them.

The other missing result is a single causal description linking the hidden state to the observed metric. Black-hole cosmologies involving [torsion](https://arxiv.org/abs/2307.12190) or [cosmological matching](https://arxiv.org/abs/2202.00641), [holographic codes](https://arxiv.org/abs/1503.06237) and [geometric descriptions of Kepler dynamics](https://arxiv.org/abs/1612.07395) suggest different ingredients. None establishes this identification. These are reading leads. There is no claim of priority, independent empirical discovery or external review.

### Reproduction

Run `python3 -B model.py` and `python3 -B -m unittest test_model` here. The [test suite](test_model.py) checks the illustrative dynamics. Only the calculus in [NH001](../../formal/horizons/NH001_Proof.lean) is formalized. The physical model is speculative.
