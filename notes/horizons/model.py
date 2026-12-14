"""Nested horizons, exploratory replay. SI throughout unless named. Standard library only."""

from dataclasses import dataclass
from math import asinh, cos, expm1, log1p, pi, sin, sqrt, tanh
import json

C = 299_792_458.0
GM_SUN = 1.3271244e20  # nominal m^3/s^2
AU = 149_597_870_700.0
PC = 648000 * AU / pi
DAY = 86400.0
YEAR = 365.25 * DAY
H0 = 67.4 * 1000 / (1e6 * PC)
OM = 0.315
OL = 1 - OM
# GRAVITY 2022 multi-star fit for Galactic scales.
M_BH = 4.297e6
R0 = 8277 * PC
# GRAVITY 2020 Table E.1 for the internally consistent S2 example.
S2_MASS = 4.261e6
S2_AXIS = 125.058e-3 * 8246.7 * AU
S2_E = 0.884649
VC = 229_000.0
# Zhu et al. 2019 Table 1, equation (4) and following text.
PB = 67.8251299228 * DAY
RES, ERR, GR = 0.03e-12, 0.15e-12, -6e-18


def log_scale(t):
    """ln(a/a0) at seconds from today in the flat matter + Lambda reference.

    sinh(x0+d)/sinh(x0) = cosh(d)+coth(x0)*sinh(d).
    Avoid subtracting two nearly equal epochs for short integrations.
    """
    x0 = asinh(sqrt(OL / OM))
    d = 1.5 * sqrt(OL) * H0 * t
    if d <= -x0:
        raise ValueError("outside expanding solution")
    k = 1 / tanh(x0)
    return (2 / 3) * log1p(((1 + k)*expm1(d) + (1 - k)*expm1(-d)) / 2)


def rate(t, f):
    """Normalized orbital frequency multiplier. f=1 tracks H. f=0 is inert."""
    h = sqrt(1 + OM * expm1(-3 * log_scale(t)))
    return 1 + f * (h - 1)


def elapsed(t, f=0.0):
    return (1 - f) * t + f * log_scale(t) / H0


def rs(mass):
    if mass <= 0:
        raise ValueError("positive mass required")
    return 2 * GM_SUN * mass / C**2


def internal_coordinate(t, parent_mass, f=0.0):
    """Unbounded log of a hypothetical scale. Never exponentiate it."""
    return C * elapsed(t, f) / rs(parent_mass)


def anomaly(phase, e):
    """Invert E - e sin E on one turn. Bisection works even at high e."""
    if not 0 <= e < 1:
        raise ValueError("an ellipse requires 0 <= e < 1")
    target = phase % (2 * pi)
    if target in (0.0, pi):
        return target
    lo, hi = 0.0, 2 * pi
    for _ in range(60):
        mid = (lo + hi) / 2
        if mid - e * sin(mid) < target:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


@dataclass(frozen=True)
class Pair:
    """Planar two-body link. Parent label selects clock units, not source mass."""
    parent_mass: float
    total_mass: float
    axis: float
    e: float
    hand: int = 1
    offset: float = 0.0

    def __post_init__(self):
        if not (self.parent_mass > 0 and self.total_mass > 0 and self.axis > 0
                and 0 <= self.e < 1 and self.hand in (-1, 1)):
            raise ValueError("invalid bound pair")

    @property
    def n(self):
        return sqrt(GM_SUN * self.total_mass / self.axis**3)

    def decode(self, t, f=0.0):
        """Returns relative (x,y,vx,vy) in fixed axes."""
        gain = self.n * rs(self.parent_mass) / C
        phase = self.offset + gain * internal_coordinate(t, self.parent_mass, f)
        E = anomaly(phase, self.e)
        edot = self.n * rate(t, f) / (1 - self.e * cos(E))
        a, b = self.axis, self.hand * self.axis * sqrt(1 - self.e**2)
        sine = 0.0 if E == pi else sin(E)
        return (a * (cos(E) - self.e), b * sine,
                -a * sine * edot, b * cos(E) * edot)


def decode_tree(code, t):
    """A root label with three bits. Returns unique leaves in barycentric coordinates.

    High bit sets wide handedness, low two bits form a child register.
    Child holds inner handedness and a half-turn phase offset.
    """
    if code not in range(8):
        raise ValueError("expected a three-bit code")
    masses = M_BH, 10.0, 1.0  # SMBH, stellar BH, companion, in solar units
    main, child, star = masses
    outer = Pair(main, sum(masses), 20000*AU, 0.1, 1-2*(code >> 2))
    inner = Pair(child, child+star, AU, 0.2, 1-2*((code >> 1) & 1), pi*(code & 1))
    wide, close = outer.decode(t), inner.decode(t)
    leaves = []
    for m, w, s in [(main, -(child+star)/sum(masses), 0),
                    (child, main/sum(masses), -star/(child+star)),
                    (star, main/sum(masses), child/(child+star))]:
        leaves.append((m, *(w*u + s*v for u, v in zip(wide, close))))
    return leaves


def timing(f_orbit, f_reference=0.0, om=OM, h0=H0):
    """Instantaneous additive shift in Pdot (s/s). Under the specified timing assumptions only."""
    return PB * (f_orbit - f_reference) * 1.5 * om * h0


def report():
    r = rs(M_BH)
    s2 = Pair(S2_MASS, S2_MASS, S2_AXIS, S2_E)
    s2_r = rs(S2_MASS)
    bh_speed = sqrt(GM_SUN * M_BH / R0)
    s2_1pn = 3 * pi * s2_r / (S2_AXIS * (1 - S2_E**2))
    # Deterministic envelope based on published input errors, not a new posterior.
    amp = timing(1)
    def scales(radius, speed):
        return {"H0_R_m_s": H0*radius, "H0_over_n": H0*radius/speed,
                "relative_FLRW_tide": (OL - OM/2)*(H0*radius/speed)**2}
    return {
        "SgrA": {"rs_AU": r/AU, "distance_in_rs": R0/r, "horizon_time_s": r/C,
                 "point_mass_km_s": bh_speed/1000, "radial_force_share": (bh_speed/VC)**2,
                 "isolated_escape_km_s": sqrt(2)*bh_speed/1000,
                 "required_mass_solar_if_same_radius_horizon": M_BH * R0/r},
        "cosmos": {"H0_per_s": H0, "Hubble_radius_Gpc": C/H0/PC/1e9,
                   "matching_Schwarzschild_mass_solar": C/H0/rs(1)},
        "S2": {"axis_AU": S2_AXIS/AU, "pericenter_rs": S2_AXIS*(1-S2_E)/s2_r,
               "period_yr": 2*pi/s2.n/YEAR, "GR_1PN_arcmin": s2_1pn*10800/pi,
               "log_units_per_turn": 2*pi*C/(s2_r*s2.n)},
        "solar_neighborhood": scales(R0, VC),
        "Earth_circular": scales(AU, sqrt(GM_SUN/AU)),
        "J1713": {"P_s": PB, "residual_ps_per_s": RES*1e12, "error_ps_per_s": ERR*1e12,
                  "GR_ps_per_s": GR*1e12, "full_shift_ps_per_s": amp*1e12,
                  "shift_over_quoted_error": (GR+amp-RES)/ERR,
                  "two_error_band_for_differential_response":
                      [(RES-GR+sign*2*ERR)/amp for sign in (-1, 1)],
                  "full_shift_ps_per_s_stress_grid":
                      [1e12*timing(1, 0, om, H0*h/67.4) for om, h in [(0.25, 60), (0.4, 80)]]},
        "code_example": {"distinct_root_states": len({tuple(decode_tree(i, 0)) for i in range(8)}),
                         "distinct_position_snapshots": len({tuple(row[:3] for row in decode_tree(i, 0))
                                                           for i in range(8)})}
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
