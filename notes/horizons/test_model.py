"""Numerical cross-checks and negative controls. Run inside this directory."""

import math
import unittest

import model as m


class ProjectionTests(unittest.TestCase):
    def test_kepler_inversion(self):
        for e in (0, 0.5, m.S2_E, 0.99999):
            for phi in (-3.1, 0, 1e-8, 2.3, 6.2, 20):
                E = m.anomaly(phi, e)
                self.assertAlmostEqual(E - e*math.sin(E), phi % math.tau, places=13)
        with self.assertRaises(ValueError):
            m.anomaly(1, 1)

    def test_local_laws(self):
        # Check the derivative by finite differences, not the velocity formula again.
        for hand in (-1, 1):
            p = m.Pair(m.M_BH, 1, m.AU, 0.6, hand)
            mu = m.GM_SUN
            for a in (0, 0.1, 0.7, 4.3):
                t = a / p.n
                x, y, vx, vy = p.decode(t)
                r = math.hypot(x, y)
                self.assertAlmostEqual((vx*vx+vy*vy-2*mu/r)*p.axis/mu, -1, places=12)
                self.assertAlmostEqual((x*vy-y*vx)/math.sqrt(mu*p.axis), hand*0.8, places=12)
                before, after = p.decode(t-10), p.decode(t+10)
                for i, component in enumerate((x, y)):
                    acc = (after[i+2]-before[i+2])/20
                    self.assertAlmostEqual(acc*r*r/mu, -component/r, places=8)

    def test_parent_clock_cancels(self):
        for f in (0, 0.5, 1):
            a = m.Pair(10, 1, m.AU, 0.3).decode(m.YEAR/3, f)
            b = m.Pair(m.M_BH, 1, m.AU, 0.3).decode(m.YEAR/3, f)
            for u, v in zip(a, b):
                self.assertTrue(math.isclose(u, v, rel_tol=1e-12))

    def test_angular_information_lost(self):
        # Removing direction bits preserves the instantaneous image at apsis.
        positions = lambda t: {tuple(row[:3] for row in m.decode_tree(i, t)) for i in range(8)}
        self.assertEqual(len(positions(0)), 2)
        self.assertEqual(len(positions(m.DAY)), 8)
        self.assertEqual(m.report()["code_example"]["distinct_root_states"], 8)

    def test_barycenter_and_no_double_count(self):
        for i in range(8):
            for t in (0, 0.2*m.YEAR, m.YEAR*100):
                leaves = m.decode_tree(i, t)
                self.assertEqual(sum(r[0] for r in leaves), m.M_BH+11)
                for j in range(1, 5):
                    parts = [row[0]*row[j] for row in leaves]
                    self.assertLessEqual(abs(sum(parts)), 1e-14*sum(map(abs, parts)))

    def test_background(self):
        self.assertEqual(m.log_scale(0), 0)
        self.assertAlmostEqual(m.log_scale(1)/m.H0, 1)
        for t in [-1e9*m.YEAR, 0, 1e9*m.YEAR]:
            dt = 1000*m.YEAR
            self.assertAlmostEqual((m.elapsed(t+dt, 1)-m.elapsed(t-dt, 1))/(2*dt),
                                   m.rate(t, 1), places=8)

    def test_clock_contrast(self):
        dt = m.YEAR*1000
        for f, g in ((0, 0), (1, 1), (1, 0), (0.28, 0.16)):
            def measured(t):
                return m.PB*m.rate(t, g)/m.rate(t, f)
            numerical = (measured(dt)-measured(-dt))/(2*dt)
            self.assertAlmostEqual(numerical*1e12, m.timing(f, g)*1e12, places=6)
        self.assertLess(abs(m.GR - m.RES), m.ERR)
        self.assertGreater(m.timing(1)+m.GR-m.RES, 39*m.ERR)

    def test_scale_checks(self):
        r = m.report()
        self.assertTrue(2e10 < r["SgrA"]["distance_in_rs"] < 2.1e10)
        self.assertTrue(12 < r["S2"]["GR_1PN_arcmin"] < 12.3)
        self.assertLess(abs(r["S2"]["period_yr"] - 16.0455), 0.002)
        self.assertLess(r["Earth_circular"]["relative_FLRW_tide"], 1e-21)


if __name__ == "__main__":
    unittest.main()
