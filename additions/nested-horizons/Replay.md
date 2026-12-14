# Numerical replay for Nested Horizons

[Model and assumptions](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/README.md) · [Reading notes](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-horizons/Sources.md) · [Five algebraic proofs](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.2/additions/nested-clock-inverse/NH013_Proof.lean)

The single Python cell below includes both parameter sets, all numerical solvers, the orbit sampler, the inverse examples and eleven tests. It uses no network, local datasets or project imports. NickPlaysCrypto developed this research with AI assistance. All example trajectories are synthetic.

Review the cell and copy it into a Python notebook or save it as `nested_horizons.py`. The replay uses Python 3.14.3, NumPy 2.4.3 and SciPy 1.17.1. Run the cell to print checks and a short report. The full output remains available as `results`. To modify a case, obtain a fresh dictionary with `cfg = read("galactic")`, change parameters and evaluate `simulate(cfg)`. The function `sample()` gives 301 planar points per compact-sector trajectory. No configuration file is required.

The implementation combines the numerical modules in one namespace. Presets replace file reads. The same numerical tests, output dictionaries and trajectories were compared with the modular version before publication. Last digits can vary across platforms. Verify the signed edition manifest independently of the numerical checks.

```python
"""Nested Horizons. Two synthetic universes, clock recovery, orbit solver and tests.
Python 3.14.3 with NumPy 2.4.3 and SciPy 1.17.1. All inputs are embedded.
"""
import itertools
import json
import math
import unittest
from collections import defaultdict
from copy import deepcopy
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import acos, cos, exp, expm1, fsum, isclose, isfinite, log, log1p, pi, sin, sqrt
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

C = 299792458.0
GM_SUN = 1.3271244e20
PC = 648000 * 149597870700.0 / pi



CASES = {
    "galactic": {
        "central_solar": 4297000,
        "environment_solar": 600,
        "h0_km_s_mpc": 67.4,
        "omega_m": 0.315,
        "scale_at_crossing": 1,
        "satellite": {
            "solar": 10,
            "at_radius": 15000,
            "pair": [
                8,
                14
            ]
        },
        "layers": [
            {
                "inner": 5000,
                "outer": 13000,
                "slope": 1.75
            },
            {
                "inner": 18000,
                "outer": 40000,
                "slope": 1.75
            }
        ],
        "sectors": [
            {
                "name": "outer",
                "weights": [
                    0,
                    1
                ],
                "probability": 0.25
            },
            {
                "name": "mixed",
                "weights": [
                    0.5,
                    0.5
                ],
                "probability": 0.5
            },
            {
                "name": "inner",
                "weights": [
                    1,
                    0
                ],
                "probability": 0.25
            }
        ],
        "circular_radii": [
            10,
            9000,
            15000,
            30000,
            50000
        ],
        "orbits": {
            "gap": [
                8,
                14
            ],
            "crossing": [
                2800,
                46000
            ]
        },
        "clock_orbit": "crossing",
        "retained": [
            0,
            1,
            3,
            4
        ],
        "phase_at_periods": 0.375
    },
    "compact": {
        "central_solar": 10,
        "environment_solar": 1,
        "h0_km_s_mpc": 67.4,
        "omega_m": 0.315,
        "scale_at_crossing": 0.8,
        "layers": [
            {
                "inner": 16,
                "outer": 26,
                "slope": 1.5
            },
            {
                "inner": 36,
                "outer": 60,
                "slope": 2
            },
            {
                "inner": 80,
                "outer": 110,
                "slope": 1
            }
        ],
        "sectors": [
            {
                "name": "outer",
                "weights": [
                    0,
                    0.1,
                    0.9
                ],
                "probability": 0.25
            },
            {
                "name": "mixed",
                "weights": [
                    0.3,
                    0.4,
                    0.3
                ],
                "probability": 0.5
            },
            {
                "name": "inner",
                "weights": [
                    0.9,
                    0.1,
                    0
                ],
                "probability": 0.25
            }
        ],
        "circular_radii": [
            10,
            21,
            32,
            45,
            70,
            95,
            140
        ],
        "orbits": {
            "gap": [
                8,
                14
            ],
            "crossing": [
                11,
                130
            ]
        },
        "clock_orbit": "crossing",
        "retained": [
            3,
            5,
            7,
            8
        ],
        "phase_at_periods": 0.42
    }
}


def read(name):
    return deepcopy(CASES[name])


def require(test, msg):
    if not test:
        raise ValueError(msg)


def distribution(p):
    return (
        len(p) > 0
        and all(isfinite(w) and w >= 0 for w in p)
        and isclose(fsum(p), 1, abs_tol=1e-13, rel_tol=0)
    )


@dataclass(frozen=True)
class Layer:
    inner: float
    outer: float
    slope: float

    def kernel(self, u):
        # dM/du, before normalization. Density has a power-law envelope
        # with a double zero at either end. Avoid raising a large radius.
        return (1 + u * (self.outer / self.inner - 1)) ** (2 - self.slope) * u**2 * (1 - u) ** 2


class Patch:
    """Numerical solution for one branch. A different branch is another geometry."""

    def __init__(self, cfg, weights):
        mass = cfg["central_solar"]
        halo = cfg["environment_solar"]
        self.om = cfg["omega_m"]
        self.a = cfg["scale_at_crossing"]
        require(
            all(isfinite(v) for v in (mass, halo, self.a, cfg["h0_km_s_mpc"]))
            and mass > 0
            and halo >= 0
            and 0 < self.om <= 1
            and self.a > 0
            and cfg["h0_km_s_mpc"] > 0,
            "flat expanding dust + Lambda required",
        )
        self.time = GM_SUN * mass / C**3
        self.h0 = cfg["h0_km_s_mpc"] * self.time / (1000 * PC)
        self.lam = self.h0**2 * (1 - self.om)  # Lambda/3 in our units
        self.total = 1 + halo / mass
        self.rb = self.a * (2 * self.total / (self.h0**2 * self.om)) ** (1 / 3)
        self.speed = self.rb * self.h0 * sqrt(self.om / self.a**3 + 1 - self.om)
        require(self.speed < 1, "matching surface outside the static chart")
        self.layers = [Layer(**w) for w in cfg["layers"]]
        require(
            len(weights) == len(self.layers) and distribution(weights),
            "mass shares must sum to one",
        )
        self.edges = [x for z in self.layers for x in (z.inner, z.outer)]
        prev = 0
        self.parts = []
        enclosed = 1.0
        # Integrate outward for m and an unnormalized lapse. Normalize
        # with the *remaining* integral, avoiding cancellation in the gap.
        for layer, weight in zip(self.layers, weights):
            i, o = layer.inner, layer.outer
            require(
                isfinite(layer.slope)
                and 0 <= layer.slope <= 4
                and prev < i < o < self.rb
                and o / i <= 1e3,
                "invalid support or slope",
            )
            # Sufficient global bound for both timelike and stable circular
            # geodesics in the entire material support, even between samples.
            require(
                i > 6 * self.total and 4 * self.lam * o**3 < 1 - 6 * self.total / i,
                "outside conservative stable-cluster domain",
            )
            norm = quad(layer.kernel, 0, 1, epsabs=1e-14, epsrel=1e-13)[0]
            dm = weight * halo / mass
            sol = self._integrate(layer, enclosed, dm, norm)
            jump = sol(1)[1]
            require(abs(sol(1)[0] - 1) < 4e-12 and jump >= 0, "layer normalization failed")
            self.parts.append((layer, enclosed, dm, norm, sol, jump))
            enclosed += dm
            prev = o
        require(abs(enclosed - self.total) < 1e-12 * self.total, "mass budget mismatch")
        self.jumps = [float(p[-1]) for p in self.parts]
        self.horizon = brentq(lambda r: 1 - 2 / r - self.lam * r * r, 2, 3)
        self.static_end = self.rb
        # All matter is outside the inner photon sphere. The critical
        # impact parameter is defined in the outer Kottler time convention.
        self.impact = 3 * sqrt(3) * exp(fsum(self.jumps)) / sqrt(1 - 27 * self.lam)

    def _integrate(self, layer, base, dm, norm):
        def rhs(u, y):
            r = layer.inner + (layer.outer - layer.inner) * u
            fracprime = layer.kernel(u) / norm
            den = r - 2 * (base + dm * y[0]) - self.lam * r**3
            return fracprime, dm * fracprime / den

        ans = solve_ivp(
            rhs,
            (0, 1),
            (0.0, 0.0),
            method="DOP853",
            dense_output=True,
            rtol=3e-14,
            atol=[3e-16, 1e-28],
            max_step=1 / 32,
        )
        require(ans.success, "radial integration failed")
        return ans.sol

    def profile(self, r):
        """m, m', eta=log(A/F)/2 relative to the outer vacuum."""
        for j, (layer, base, dm, norm, sol, jump) in enumerate(self.parts):
            if r <= layer.inner:
                return base, 0.0, -fsum(self.jumps[j:])
            if r < layer.outer:
                width = layer.outer - layer.inner
                u = (r - layer.inner) / width
                f, partial = sol(u)
                return (
                    float(base + dm * f),
                    dm * layer.kernel(u) / (width * norm),
                    float(partial - jump - fsum(self.jumps[j + 1 :])),
                )
        return self.total, 0.0, 0.0

    def field(self, r):
        require(self.horizon < r <= self.static_end, "point outside the static patch at crossing")
        m, d, eta = self.profile(r)
        x, y = m / r, self.lam * r * r
        F = 1 - 2 * x - y
        require(F > 0, "radial coefficient is nonpositive")
        return m, d, eta, F, log1p(-2 * x - y) + 2 * eta, (x - y) / (r * F)

    def circle(self, r):
        m, d, eta, F, _logA, phip = self.field(r)
        x, y = m / r, self.lam * r * r
        require(x > y and 3 * x < 1, "no timelike circular geodesic")
        w = exp(2 * eta) * (x - y)  # r^2 Omega^2
        z = exp(2 * eta) * (1 - 3 * x)
        k = 4 * (1 - 3 * x) + 2 * d + F * (d - 3 * x) / (x - y)
        require(k > 0, "radial orbit instability")
        rho = d / (4 * pi * r * r)
        return {
            "r": r,
            "m": m,
            "eta": eta,
            "rho": rho,
            "p_t": rho * r * phip / 2,
            "omega": sqrt(w) / r,
            "proper_rate": sqrt(z),
            "kappa_over_omega": sqrt(k),
            "mass_inverse": r * (w + y * z) / (z + 3 * w),
            "photon_transfer": sqrt(z) / (1 + self.speed),
        }

    def boundary(self):
        # Compute 1-F without subtracting close numbers in the weak field.
        v2 = 2 * self.total / self.rb + self.lam * self.rb**2
        dust = self.h0**2 * self.om * (self.rb / self.a) ** 3 / 2
        return {
            "radius_pc": self.rb * self.time * C / PC,
            "speed_over_c": self.speed,
            "mass_error": abs(dust / self.total - 1),
            "speed_squared_relative_error": abs(v2 / self.speed**2 - 1),
            "radial_frequency_factor": 1 / (1 + self.speed),
        }

    def diagnostic(self):
        # Form orthonormal Einstein components from independent finite differences
        # of log A and F at interior points. Subtract the cosmological term.
        err = [0.0, 0.0, 0.0]
        for layer in self.layers:
            for j in range(1, 10):
                r = layer.inner + (layer.outer - layer.inner) * j / 10
                h = min(r, layer.outer - layer.inner) * 0.0008
                row = [self.field(r + n * h) for n in (-2, -1, 0, 1, 2)]
                m, d, _eta, F, _a, phip = row[2]

                def first(q, h=h):
                    return (q[0] - 8 * q[1] + 8 * q[3] - q[4]) / (12 * h)

                def second(q, h=h):
                    return (-q[0] + 16 * q[1] - 30 * q[2] + 16 * q[3] - q[4]) / (12 * h * h)

                psi = [v[4] / 2 for v in row]
                # Use F-1 from mass rather than a difference of near-unit F.
                fp = first(
                    [
                        -2 * v[0] / (r + n * h) - self.lam * (r + n * h) ** 2
                        for n, v in zip(range(-2, 3), row)
                    ]
                )
                p, pp = first(psi), second(psi)
                c = 3 * self.lam * r * r
                t = 2 * m / r + self.lam * r * r
                e = [
                    t - r * fp - c - 2 * d,
                    2 * r * F * p - t + c,
                    F * (pp + p * p + p / r) * r * r
                    + fp * (p + 1 / r) * r * r / 2
                    + c
                    - d * r * phip,
                ]
                err = [max(x, abs(y) / (m / r)) for x, y in zip(err, e)]
        return err


def gap_comparison(a, b):
    """log clocks A vs B. Independent radial-force integral, same exterior."""
    require(
        a.edges == b.edges and a.lam == b.lam and a.total == b.total,
        "comparison requires equal background and support grid",
    )

    def kernel(r):
        x, y = a.profile(r)[0] / r, b.profile(r)[0] / r
        l = a.lam * r * r
        return (x - y) * (1 - 3 * l) / (r * (1 - 2 * x - l) * (1 - 2 * y - l))

    return -fsum(
        quad(kernel, i, j, epsabs=1e-21, epsrel=1e-10)[0] for i, j in zip(a.edges, a.edges[1:])
    )


class Orbit:
    def __init__(self, patch, pair, order=64):
        self.patch = patch
        p, a = pair
        require(patch.horizon < p < a <= patch.rb, "turning radii outside chart or unordered")
        # Keep both turning points well within the stable circular domain.
        require(
            p > 6 * patch.total and 4 * patch.lam * a**3 < 1 - 6 * patch.total / p,
            "outside conservative bound-orbit regime",
        )
        self.p, self.a = p, a
        lp, la = patch.field(p)[4], patch.field(a)[4]
        self.L2 = expm1(la - lp) / (p**-2 - exp(la - lp) / a**2)
        require(self.L2 > 0, "nonphysical angular momentum")
        self.L = sqrt(self.L2)
        self.logE2 = lp + log1p(self.L2 / p**2)
        self.E = exp(self.logE2 / 2)
        # r = mean - half*cos(chi). Split at every matter boundary.
        mean, half = (a + p) / 2, (a - p) / 2
        cuts = [0.0] + [acos((mean - r) / half) for r in patch.edges if p < r < a] + [pi]
        nodes, weights = np.polynomial.legendre.leggauss(order)
        pieces = []
        for left, right in itertools.pairwise(cuts):
            for node, w in zip(nodes, weights):
                chi = (left + right + (right - left) * node) / 2
                r = mean - half * cos(chi)
                F, logA = patch.field(r)[3:5]
                U = (1 + self.L2 / r**2) * expm1(self.logE2 - logA - log1p(self.L2 / r**2))
                require(U > 0, "forbidden radial interval")
                dr = w * (right - left) * half * sin(chi)  # includes return
                dtau = dr / sqrt(F * U)
                pieces.append(
                    (
                        dtau,
                        dtau * self.E * exp(-logA),
                        dtau * self.L / r**2,
                        dr * sqrt(U / F) / (2 * pi),
                    )
                )
        self.Tau, self.T, self.Phi, self.Jr = [fsum(z) for z in zip(*pieces)]
        self.wr, self.wp = 2 * pi / self.T, self.Phi / self.T

    def integrate(self):
        # Independent second-order geodesic integration. No use of quadrature
        # periods to choose the apocenter/pericenter or to measure the angle.
        def rhs(tau, state):
            r, v, _t, _phi = state
            m, d, _eta, F, logA, phip = self.patch.field(r)
            fp = 2 * (m / r - d - self.patch.lam * r * r) / r
            udot = self.E * exp(-logA)
            return (
                v,
                fp * v * v / (2 * F) + F * (self.L2 / r**3 - phip * self.E * udot),
                udot,
                self.L / r**2,
            )

        def turn(tau, state):
            return state[1]

        turn.direction = 1
        turn.terminal = 2  # first crossing is the initial point
        scale = 2 * pi * ((self.a + self.p) / 2) ** 1.5
        sol = solve_ivp(
            rhs,
            (0, 2.5 * scale),
            (self.p, 0, 0, 0),
            method="DOP853",
            dense_output=True,
            rtol=1e-12,
            atol=[1e-13, 1e-17, 1e-13, 1e-14],
            max_step=scale / 400,
            events=turn,
        )
        require(sol.success and len(sol.t_events[0]) == 2, "next pericenter not resolved")
        self.path = sol
        p, _v, t, phi = sol.y[:, -1]
        delta = max(
            abs(sol.t[-1] / self.Tau - 1),
            abs(p / self.p - 1),
            abs(t / self.T - 1),
            abs(phi - self.Phi),
        )
        require(delta < 2e-7, "period or angle failed direct integration")
        return float(delta)

    def project(self, theta_r, theta_phi):
        """Torus map given the orbit. Interpolate the periodic azimuth correction."""
        s = (theta_r / (2 * pi)) % 1
        end = self.path.t[-1]
        T = self.path.y[2, -1]
        tau = brentq(lambda tau: self.path.sol(tau)[2] - s * T, 0, end) if s else 0.0
        r, v, _t, phi = self.path.sol(tau)
        phi = theta_phi + phi - self.path.y[3, -1] * s
        F, logA = self.patch.field(r)[3:5]
        u = [self.E * exp(-logA), v, 0.0, self.L / r**2]
        norm = -exp(logA) * u[0] ** 2 + v**2 / F + r * r * u[3] ** 2
        require(abs(norm + 1) < 1e-9, "four-velocity left the mass shell")
        return {"x": r * cos(phi), "y": r * sin(phi), "r": r, "u_t_r_theta_phi": u, "norm": norm}

    def report(self):
        delta = self.integrate()
        return {
            "energy_per_rest": self.E,
            "L": self.L,
            "radial_action": self.Jr,
            "period_seconds": self.T * self.patch.time,
            "proper_seconds": self.Tau * self.patch.time,
            "omega_r": self.wr,
            "omega_phi": self.wp,
            "advance_arcmin": (self.Phi - 2 * pi) * 10800 / pi,
            "independent_error": delta,
        }


def chart(patch, r, mode):
    """ds^2=-N^2 dT^2 + h(dr-v dT)^2 + r^2 dOmega^2."""
    m, _d, eta, F, _la, _phip = patch.field(r)
    if mode == "bridge":
        # Smoothly reverse the tilt between two radii in the vacuum collar.
        # This is a choice of observers. Its lapse is allowed to vary.
        w = log(r / patch.edges[-1]) / log(patch.rb / patch.edges[-1])
        s = min(1.0, max(0.0, (w - 0.25) * 2))
        direction = 2 * s**3 * (10 + s * (-15 + 6 * s)) - 1
    else:
        direction = {"in": -1, "out": 1, "static": 0}[mode]
    u = direction * sqrt(2 * m / r + patch.lam * r * r)
    h = (1 - u * u) / F
    N = exp(eta) / sqrt(h)
    v = N * u / sqrt(h)
    return N, h, v, u


def vector(patch, point, mode):
    r = point["r"]
    ut, ur, _, up = point["u_t_r_theta_phi"]
    N, h, v, u = chart(patch, r, mode)
    F, la = patch.field(r)[3:5]
    dT = ut - u * ur / sqrt(F * exp(la))
    energy = N * dT
    radial = sqrt(h) * (ur - v * dT)
    az = r * up
    return {
        "tilt": u,
        "lapse": N,
        "h": h,
        "flow": v,
        "momentum_per_rest": [energy, radial, 0.0, az],
        "norm": -(energy**2) + radial**2 + az**2,
        "killing": N * energy + v * radial,
    }


def local_child(cfg, parent):
    """Small satellite on a circular orbit, no contribution at background order."""
    s = cfg["satellite"]
    ratio = s["solar"] / cfg["central_solar"]
    R = s["at_radius"]
    center = parent.circle(R)
    require(
        0 < ratio < 1e-4 and R > 100 and center["rho"] == 0,
        "satellite needs an extreme mass ratio in a weak-field vacuum gap",
    )
    # Use the enclosed mass for a local weak-field Hill estimate.
    hill = R * (ratio / (3 * center["m"])) ** (1 / 3)
    eta = max(s["pair"]) * ratio / hill
    require(eta < 0.01, "subsystem exceeds the chosen scale-separation guard")
    # Evaluate the local Kottler metric with the same dimensional Lambda.
    # Its isolated matching radius is not a second physical vacuole.
    local = dict(
        cfg,
        central_solar=s["solar"],
        environment_solar=0,
        layers=[{"inner": 100, "outer": 200, "slope": 2}],
    )
    require(max(s["pair"]) < 100, "local demonstration requires r < 100")
    inner = Orbit(Patch(local, [1]), s["pair"])
    own = inner.T * inner.patch.time
    return {
        "mass_ratio": ratio,
        "apocenter_over_hill": eta,
        "leading_tidal_ratio": eta**3 / 3,
        "local_period_seconds": own,
        "parent_time_period_seconds": own / center["proper_rate"],
        "parent_proper_rate": center["proper_rate"],
    }


def word(s,a,b):
    # At the root use a+i*s, then b_i + j*(a+i*s) in each child.
    return tuple((b[i]+j*(a+i*s))%3 for i in range(3) for j in range(3))


def combine(i, j, a, b):
    # Invert f(t)=offset+t*label over F_3. Output the missing value
    # alongside the label, so the transformation on the pair is reversible.
    label = ((b - a) * pow(j - i, -1, 3)) % 3
    missing = 3 - i - j
    return label, (a + (missing - i) * label) % 3


@lru_cache(maxsize=512)
def recovery(retained):
    require(
        len(set(retained)) == len(retained)
        and all(type(i) is int and 0 <= i < 9 for i in retained),
        "invalid retained leaves",
    )
    pairs = []
    for block in range(3):
        jj = [i for i in range(3) if 3 * block + i in retained]
        if len(jj) >= 2:
            pairs.append((block, *jj[:2]))
    require(len(pairs) >= 2, "these erasures destroy the clock")
    pairs = pairs[:2]
    used = [3 * i + j for i, a, b in pairs for j in (a, b)]
    rows = []
    for label in range(3):
        for a in range(3):
            for b in product(range(3), repeat=3):
                x = word(label, a, b)
                (y, g), (z, h) = [combine(j, k, x[3 * i + j], x[3 * i + k]) for i, j, k in pairs]
                value, f = combine(pairs[0][0], pairs[1][0], y, z)
                # Remaining shares include all losses. Tracing them out
                # must yield the original coherent state for every input.
                env = (f, g, h) + tuple(x[i] for i in range(9) if i not in used)
                generator = (x[4] - x[3] - x[1] + x[0]) % 3
                rows.append((label, value, env, generator))
    return rows


def decode(psi, retained, phases=(1, 1, 1)):
    envs = defaultdict(lambda: np.zeros(3, complex))
    for label, value, env, generator in recovery(tuple(retained)):
        envs[env][value] += phases[generator] * psi[label] / 9
    mat = np.stack(list(envs.values()), axis=1)
    return mat @ mat.conj().T


def run_clock(orb, periods, retained):
    # A diagonal four-leaf interaction can implement these phases because
    # its logical label equals x11 - x10 - x01 + x00 on every basis word.
    theta = np.array([0, orb.wr, orb.wp]) * periods * orb.T
    psi = np.exp(1j * theta) / sqrt(3)
    rho = decode(np.ones(3) / sqrt(3), retained, np.exp(1j * theta))
    error = float(np.max(abs(rho - np.outer(psi, psi.conj()))))
    require(error < 1e-12, "logical phase recovery failed")
    phases = np.angle(rho[1:, 0])
    return {
        "max_coherence_error": error,
        "angles_rad": phases.tolist(),
        "position": orb.project(*phases),
    }


def branch(cfg, sector, patch):
    circles = [patch.circle(r) for r in cfg["circular_radii"]]
    require(
        len(circles) > 0
        and all(abs(x["m"] - x["mass_inverse"]) < 1e-10 * patch.total for x in circles),
        "inverse mass reconstruction failed",
    )
    orbits = {k: Orbit(patch, p) for k, p in cfg["orbits"].items()}
    reports = {k: o.report() for k, o in orbits.items()}
    readout = orbits[cfg["clock_orbit"]]
    require(
        isfinite(cfg["phase_at_periods"]) and 0 <= cfg["phase_at_periods"] < 1,
        "clock sample must lie in the first period",
    )
    code = run_clock(readout, cfg["phase_at_periods"], cfg["retained"])
    charts = {
        mode: vector(patch, code["position"], mode) for mode in ("static", "in", "out", "bridge")
    }
    require(
        all(
            abs(z["norm"] + 1) < 1e-9 and abs(z["killing"] - readout.E) < 1e-10
            for z in charts.values()
        ),
        "inconsistent time slicing",
    )
    tests = patch.diagnostic()
    require(max(tests) < 1e-6, "radial Einstein equation check failed")
    bound = patch.boundary()
    require(
        max(bound["mass_error"], bound["speed_squared_relative_error"]) < 1e-11,
        "junction check failed",
    )
    result = {
        "probability": sector["probability"],
        "weights": sector["weights"],
        "total_mass_units": patch.total,
        "boundary": bound,
        "black_hole_root": patch.horizon,
        "b_critical": patch.impact,
        "layer_log_delays": patch.jumps,
        "inner_rate_shift": expm1(-fsum(patch.jumps)),
        "field_errors": tests,
        "circles": circles,
        "orbits": reports,
        "encoded_clock": code,
        "frames": charts,
    }
    if cfg.get("satellite"):
        result["test_satellite"] = local_child(cfg, patch)
    return result


def simulate(cfg):
    sectors = cfg["sectors"]
    require(distribution([s["probability"] for s in sectors]), "invalid probabilities")
    require(len({s["name"] for s in sectors}) == len(sectors), "duplicate sector name")
    require(cfg["clock_orbit"] in cfg["orbits"], "unknown clock orbit")
    patches = [Patch(cfg, s["weights"]) for s in sectors]
    out = {}
    for p, s in zip(patches, sectors):
        item = branch(cfg, s, p)
        integral = gap_comparison(p, patches[0])
        require(
            abs(integral + fsum(p.jumps) - fsum(patches[0].jumps)) < 1e-12,
            "independent lapse check failed",
        )
        item["inner_log_clock_vs_first"] = integral
        out[s["name"]] = item
    # Compare sectors at a common scale of the cosmic junction. Weights
    # apply to observables after solving the conditional metrics.
    means = {
        k: fsum(row["probability"] * row["orbits"][k]["advance_arcmin"] for row in out.values())
        for k in cfg["orbits"]
    }
    return {
        "schema": "nested-horizons-v1",
        "kind": "synthetic",
        "parameters": cfg,
        "sectors": out,
        "mean_advance_arcmin": means,
    }


def inverse(cfg, samples):
    """Invert inter-layer proper angular frequencies and a known total."""
    base = cfg["central_solar"]
    fraction = cfg["environment_solar"] / base
    require(fraction > 0, "the allocation is undefined with no matter")
    ref = Patch(cfg, [1.0] + [0.0] * (len(cfg["layers"]) - 1))
    require(len(samples) == len(ref.layers) - 1, "supply an orbit between each pair of layers")
    masses = [1.0]
    for j, (r, proper_omega) in enumerate(samples):
        require(
            ref.layers[j].outer < r < ref.layers[j + 1].inner and proper_omega > 0,
            "each probe must be in a different gap in radial order",
        )
        u = (r * proper_omega) ** 2
        masses.append(r * (u + ref.lam * r * r) / (1 + 3 * u))
    masses.append(1 + fraction)
    raw = np.diff(masses) / fraction
    require(min(raw) >= -1e-9, "inconsistent mass order")
    w = np.maximum(raw, 0)
    return (w / sum(w)).tolist()


def predict(cfg, weights):
    target = Patch(cfg, weights)
    data = []
    for i, j in zip(target.layers, target.layers[1:]):
        r = sqrt(i.outer * j.inner)
        c = target.circle(r)
        data.append((r, c["omega"] / c["proper_rate"]))
    w = inverse(cfg, data)
    inferred = Patch(cfg, w)
    pair = cfg["orbits"]["crossing"]
    predicted = Orbit(inferred, pair).Phi
    return {
        "injected": weights,
        "probes": data,
        "inferred": w,
        "max_weight_error": max(abs(x - y) for x, y in zip(w, weights)),
        "predicted_angle_rad": predicted,
        "withheld_angle_error_rad": abs(predicted - Orbit(target, pair).Phi),
    }


def indistinguishable(cfg):
    """Two different profiles with the same exterior and same inner clock."""

    def eta(w):
        return -fsum(Patch(cfg, w).jumps)

    pure = [0.0, 1.0, 0.0]
    q = brentq(lambda t: eta([t, 0, 1 - t]) - eta(pure), 0, 1, xtol=1e-14)
    mixed = [q, 0, 1 - q]

    def angle(w):
        return Orbit(Patch(cfg, w), cfg["orbits"]["crossing"]).Phi

    return {
        "profile_a": pure,
        "profile_b": mixed,
        "relative_gap_clock_difference": expm1(eta(pure) - eta(mixed)),
        "crossing_angle_difference_rad": angle(mixed) - angle(pure),
    }


def examples():
    g, c = read("galactic"), read("compact")
    return {
        "galactic": predict(g, [0.37, 0.63]),
        "compact": predict(c, [0.13, 0.58, 0.29]),
        "degeneracy": indistinguishable(c),
    }


def sample():
    cfg = read("compact")
    out = []
    for s in cfg["sectors"]:
        p = Patch(cfg, s["weights"])
        o = Orbit(p, cfg["orbits"]["crossing"])
        o.integrate()
        path = o.path
        xy = []
        for i in range(301):
            t = path.y[2, -1] * (i / 300)
            tau = brentq(lambda z, path=path, t=t: path.sol(z)[2] - t, 0, path.t[-1])
            r, _, _, phi = path.sol(tau)
            xy.append([round(float(r * cos(phi)), 3), round(float(r * sin(phi)), 3)])
        out.append(
            {
                "name": s["name"],
                "weights": s["weights"],
                "periodMs": o.T * p.time * 1000,
                "shiftDegrees": o.Phi * 180 / 3.141592653589793 - 360,
                "xy": xy,
            }
        )
    return out


class Framework(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.g = read("galactic")
        cls.c = read("compact")
        cls.results = [simulate(cfg) for cfg in (cls.g, cls.c)]

    def test_equal_exterior_changed_interior(self):
        for result in self.results:
            rows = list(result["sectors"].values())
            a, b = rows[0], rows[-1]
            self.assertEqual(a["boundary"], b["boundary"])
            self.assertEqual(a["circles"][-1], b["circles"][-1])
            self.assertGreater(a["inner_rate_shift"], b["inner_rate_shift"])
            self.assertLess(a["b_critical"], b["b_critical"])
            self.assertAlmostEqual(
                a["circles"][0]["omega"] * a["b_critical"],
                b["circles"][0]["omega"] * b["b_critical"],
                13,
            )
            self.assertGreater(
                abs(
                    a["orbits"]["crossing"]["advance_arcmin"]
                    - b["orbits"]["crossing"]["advance_arcmin"]
                ),
                0.1,
            )
            self.assertLess(
                abs(a["orbits"]["gap"]["advance_arcmin"] - b["orbits"]["gap"]["advance_arcmin"]),
                2e-6,
            )

    def test_independent_solutions(self):
        for result in self.results:
            for z in result["sectors"].values():
                self.assertLess(max(z["field_errors"]), 1e-7)
                self.assertLess(max(o["independent_error"] for o in z["orbits"].values()), 1e-8)
                for v in z["circles"]:
                    self.assertLess(abs(v["mass_inverse"] - v["m"]), 1e-13)
                    self.assertTrue(0 <= v["p_t"] <= v["rho"])

    def test_vacuum_limit(self):
        # Dust cosmology without Lambda leaves exact Schwarzschild inside.
        g = dict(self.g, omega_m=1.0, environment_solar=0)
        z = Patch(g, [0.3, 0.7])
        self.assertEqual(z.horizon, 2.0)
        self.assertAlmostEqual(z.impact, 3 * math.sqrt(3))
        self.assertAlmostEqual(z.circle(10)["kappa_over_omega"] ** 2, 0.4)
        for p, a in g["orbits"].values():
            e, l = (a - p) / (a + p), 2 * a * p / (a + p)
            darwin = quad(
                lambda x, p0=l, e0=e: math.sqrt(p0 / (p0 - 6 - 2 * e0 * math.cos(x))),
                0,
                2 * math.pi,
            )[0]
            self.assertLess(abs(darwin - Orbit(z, [p, a]).Phi), 2e-9)

    def test_order_quadrature(self):
        a, b = Patch(self.c, [1.0, 0.0, 0.0]), Patch(self.c, [0.0, 0.0, 1.0])
        self.assertLess(gap_comparison(a, b), 0)
        self.assertLess(abs(gap_comparison(a, b) + sum(a.jumps) - sum(b.jumps)), 1e-14)
        orbit = self.c["orbits"]["crossing"]
        self.assertLess(abs(Orbit(a, orbit, 40).Phi - Orbit(a, orbit, 80).Phi), 1e-8)

    def test_bridge_changes_sign_and_agrees_with_moving_boundary(self):
        p = Patch(self.c, [0.2, 0.3, 0.5])
        self.assertLess(chart(p, 3, "bridge")[2], 0)
        r = math.sqrt(p.edges[-1] * p.rb)
        N, h, v, u = chart(p, r, "bridge")
        self.assertGreater(h, 1)
        self.assertAlmostEqual(v, 0, 14)
        self.assertAlmostEqual(chart(p, p.rb, "bridge")[2], p.speed, 14)
        for q in np.geomspace(2.1, p.rb, 73):
            for mode in ("out", "in", "bridge", "static"):
                N, h, v, u = chart(p, q, mode)
                self.assertAlmostEqual(N * N - h * v * v, math.exp(p.field(q)[4]), 12)
                self.assertAlmostEqual((1 - u * u) / h, p.field(q)[3], 12)

    def test_time_slicing_at_nonzero_radial_momentum(self):
        p = Patch(self.c, [0.4, 0.3, 0.3])
        o = Orbit(p, [11, 130])
        o.integrate()
        x = o.project(0.9, 0.7)
        self.assertGreater(abs(x["u_t_r_theta_phi"][1]), 0.001)
        frames = [vector(p, x, m) for m in ("in", "out", "bridge", "static")]
        self.assertNotAlmostEqual(
            frames[0]["momentum_per_rest"][0], frames[1]["momentum_per_rest"][0], 6
        )
        for f in frames:
            self.assertAlmostEqual(f["killing"], o.E, 12)
            self.assertAlmostEqual(f["norm"], -1, 10)

    def test_cosmic_boundary_drift(self):
        p = Patch(self.g, [0.5, 0.5])
        q = Patch(dict(self.g, scale_at_crossing=0.5), [0.5, 0.5])
        self.assertAlmostEqual(p.rb / q.rb, 2)
        self.assertEqual(p.circle(10)["omega"], q.circle(10)["omega"])
        self.assertNotEqual(p.circle(10)["photon_transfer"], q.circle(10)["photon_transfer"])
        self.assertAlmostEqual((1 - p.speed) / (1 - p.speed**2), 1 / (1 + p.speed), 14)

    def test_erasure_channels(self):
        state = np.array([1 + 2j, 3 - 1j, -2j]) / math.sqrt(19)
        counts = [0] * 10
        for bitmap in range(512):
            subset = [j for j in range(9) if bitmap >> j & 1]
            authorized = sum(sum(3 * b + j in subset for j in range(3)) >= 2 for b in range(3)) >= 2
            if authorized:
                counts[9 - len(subset)] += 1
                self.assertLess(
                    np.max(abs(decode(state, subset) - np.outer(state, state.conj()))), 1e-13
                )
            else:
                with self.assertRaises(ValueError):
                    decode(state, subset)
        self.assertEqual(counts, [1, 9, 36, 84, 99, 27, 0, 0, 0, 0])

    def test_projection_against_direct_geodesic(self):
        p = Patch(self.c, [0.4, 0.3, 0.3])
        o = Orbit(p, [11, 130])
        o.integrate()
        for s in (0.03, 0.21, 0.47, 0.55, 0.71, 0.98):
            z = run_clock(o, s, [1, 2, 6, 7])["position"]
            tau = brentq(lambda x, s=s: o.path.sol(x)[2] - s * o.path.y[2, -1], 0, o.path.t[-1])
            r, _, _, phi = o.path.sol(tau)
            self.assertLess(
                math.hypot(z["x"] - r * math.cos(phi), z["y"] - r * math.sin(phi)), 2e-6
            )

    def test_reconstruct_and_hide(self):
        e = examples()
        for row in ("galactic", "compact"):
            self.assertLess(e[row]["max_weight_error"], 1e-10)
            self.assertLess(e[row]["withheld_angle_error_rad"], 1e-8)
        self.assertLess(abs(e["degeneracy"]["relative_gap_clock_difference"]), 1e-14)
        self.assertGreater(abs(e["degeneracy"]["crossing_angle_difference_rad"]), 1e-4)

    def test_backreaction_guard_and_input_errors(self):
        p = Patch(self.g, [1, 0])
        self.assertLess(
            self.results[0]["sectors"]["inner"]["test_satellite"]["apocenter_over_hill"], 0.01
        )

        with self.assertRaises(ValueError):
            local_child(dict(self.g, satellite=dict(self.g["satellite"], solar=1e5)), p)
        for weights in ([0.2, 0.3], [1.1, -0.1], [1.0]):
            with self.assertRaises(ValueError):
                Patch(self.g, weights)
        for r in (1, 2, 4, 5.8, 2 * p.rb):
            with self.assertRaises(ValueError):
                p.circle(r)
        for bad in ([4, 7], [9, 9], [50, 10]):
            with self.assertRaises(ValueError):
                Orbit(p, bad)
        with self.assertRaises(ValueError):
            Patch(dict(self.g, layers=list(reversed(self.g["layers"]))), [0.5, 0.5])
        with self.assertRaises(ValueError):
            simulate(dict(self.g, sectors=[self.g["sectors"][0]]))


def replay():
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Framework)
    results = unittest.TextTestRunner(verbosity=1).run(suite)
    if not results.wasSuccessful():
        raise AssertionError("Check the input or software versions")
    return {"galactic": simulate(read("galactic")), "compact": simulate(read("compact")),
            "inference": examples()}


if __name__ == "__main__":
    results = replay()
    for case in ("galactic", "compact"):
        print(case, "advance in arcminutes per period")
        for label, entry in results[case]["sectors"].items():
            print(label, entry["orbits"]["crossing"]["advance_arcmin"])
    print(json.dumps(results["inference"], indent=2))
```
