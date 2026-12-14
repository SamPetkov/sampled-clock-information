"""Deterministic regression checks, not a replacement for analytic proofs."""
import sys
import unittest
from fractions import Fraction as F
from math import factorial
from pathlib import Path

import numpy as np
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'src'))
from information import (alias_expansion, cycle_coefficient, cycle_marks,
    cycle_return_exact, ehrenfest_fraction, frozen_fraction, gaussian_fraction,
    generator_fraction, skellam_fraction, variable_rate_fraction)


class InformationTests(unittest.TestCase):
    def test_skellam_reference(self):
        for lam, target in [(0.1, .904913656719991), (1,.398591887387228),
                            (10,.047890794822647)]:
            with self.subTest(lam=lam):
                value, tail, _ = skellam_fraction(lam)
                self.assertLess(abs(value-target), 1e-12)
                self.assertLessEqual(tail, 1e-13)

    def test_skellam_bounds(self):
        for lam in np.logspace(-4,4,33):
            with self.subTest(lam=lam):
                value, tail, _ = skellam_fraction(float(lam))
                self.assertGreaterEqual(value+tail+1e-11, 1/(1+2*lam))
                self.assertLessEqual(value, min(1,2/lam)+1e-11)

    def test_skellam_small_scale(self):
        lam = 1e-3
        value, _, _ = skellam_fraction(lam)
        self.assertLess(abs((1-value)/lam-1), .001)

    def test_skellam_large_scale_formal_correction(self):
        # A numerical check only: the higher-order expansion is NOT a theorem
        # of this manuscript.
        lam = 1000.
        value, _, _ = skellam_fraction(lam)
        self.assertLess(abs(lam**2*(value-1/(2*lam))+.25), .001)

    def test_single_particle_closed_form(self):
        for lam in [.001,.1,1,5]:
            self.assertAlmostEqual(ehrenfest_fraction(1,lam),
                                   4*lam/np.expm1(4*lam), places=12)

    def test_ehrenfest_independent_generator(self):
        for omega in [2,3,7]:
            embedded = np.zeros((omega+1,omega+1))
            for n in range(omega+1):
                if n < omega: embedded[n,n+1] = (omega-n)/omega
                if n: embedded[n,n-1] = n/omega
            from scipy.stats import binom
            pi = binom.pmf(np.arange(omega+1), omega, .5)
            for lam in [.01,.2,1,4]:
                with self.subTest(omega=omega,lam=lam):
                    self.assertAlmostEqual(ehrenfest_fraction(omega,lam),
                        generator_fraction(embedded,pi,lam), places=11)

    def test_ehrenfest_refinement(self):
        for omega in [1,4,20]:
            for lam in [.1,1,5,15]:
                self.assertLessEqual(ehrenfest_fraction(omega,lam),
                                     ehrenfest_fraction(omega,lam/3)+1e-12)

    def test_ehrenfest_recovery(self):
        for omega in [1,4,20]:
            lam = .005
            self.assertLessEqual(1-ehrenfest_fraction(omega,lam),2*lam+1e-12)

    def test_crossover_population_limit(self):
        for lam in [.1,1,5]:
            f,_,_ = skellam_fraction(lam)
            e1 = abs(ehrenfest_fraction(10,lam)-f)
            e2 = abs(ehrenfest_fraction(100,lam)-f)
            self.assertLess(e2,e1)

    def test_gaussian_event_scale_disagreement(self):
        self.assertGreater(gaussian_fraction(1000,.1),4.9)
        self.assertLess(ehrenfest_fraction(100,.1),1)
        self.assertAlmostEqual(gaussian_fraction(10000,1),.5,delta=.0002)

    def test_cycle_alias_orders_exact(self):
        for g in range(2,7):
            out = alias_expansion(cycle_marks(g),[F(1,g)]*g,g)
            self.assertEqual(out['order'],g)
            self.assertEqual(out['coefficient'],F(g*g,g**g))

    def test_triangle_same_gaussian_different_alias(self):
        a = [(1,0),(0,1),(-1,-1)]
        b = a+[(-x,-y) for x,y in a]
        sa, sb = sp.Matrix(a).T, sp.Matrix(b).T
        self.assertEqual(sa*sa.T/3,sb*sb.T/6)
        self.assertEqual(sa*sp.ones(3,1),sp.zeros(2,1))
        self.assertEqual(sb*sp.ones(6,1),sp.zeros(2,1))
        ra=alias_expansion(a,[F(1,3)]*3,3)
        rb=alias_expansion(b,[F(1,6)]*6,3)
        self.assertEqual((ra['loss_power'],ra['coefficient']),(2,F(1,3)))
        self.assertEqual((rb['loss_power'],rb['coefficient']),(1,F(1,2)))

    def test_cycle_stirling_independent_exact(self):
        for g in range(2,7):
            for omega in range(1,5):
                with self.subTest(g=g,omega=omega):
                    self.assertEqual(cycle_coefficient(omega,g),
                        F(g*g,factorial(g))*cycle_return_exact(omega,g))

    def test_cycle_low_degree_polynomials(self):
        for omega in range(1,30):
            self.assertEqual(cycle_coefficient(omega,2),1+F(1,omega))
            self.assertEqual(cycle_coefficient(omega,3),
                             F(1,3)+F(1,2*omega)+F(2,3*omega**2))

    def test_frozen_vs_skellam(self):
        for lam in [.01,.1,1,3]:
            value,tail=frozen_fraction([(1,),(-1,)],[.5,.5],lam,35)
            exact,bt,_=skellam_fraction(lam)
            self.assertLess(abs(value-exact),tail+bt+1e-11)

    def test_triangle_loss_order_numerically(self):
        lam=.01
        value,tail=frozen_fraction([(1,0),(0,1),(-1,-1)],[1/3]*3,lam,10)
        self.assertLess(tail,1e-20)
        self.assertLess(abs((1-value)/lam**2-1/3),.003)

    def test_reporter_rank(self):
        for g in range(2,9):
            s=sp.Matrix(cycle_marks(g)).T
            ones=sp.ones(1,g)
            reporter=sp.zeros(1,g); reporter[0,0]=1
            self.assertEqual(s.rank(),g-1)
            self.assertEqual(s.col_join(ones).rank(),g)
            self.assertEqual(s.col_join(reporter).rank(),g)

    def test_one_way_no_loss(self):
        # Exact row-space certificate, not absence of a short enumerated alias.
        s=sp.Matrix([[1,1,1]])
        self.assertEqual(s.col_join(sp.ones(1,3)).rank(),s.rank())
        value,tail=frozen_fraction([(1,),(1,),(1,)],[.2,.3,.5],2,25)
        self.assertEqual(value,1)

    def test_holding_time_quadratic_coefficient(self):
        cases=[([1,2,3,4],.25),([1,2,1,3,2],2/15)]
        for rates,expected in cases:
            t=1e-4
            value=variable_rate_fraction(rates,t)
            self.assertAlmostEqual((1-value)/t**2,expected,delta=.001)

    def test_homogeneous_cycle_no_holding_term(self):
        t=.001
        value=variable_rate_fraction([1,1,1,1],t)
        self.assertLess((1-value)/t**2,.001)

    def test_rare_reversal_crossover(self):
        for g in [3,4]:
            marks=cycle_marks(g)
            marks=marks+tuple(tuple(-x for x in v) for v in marks)
            lam=.005
            for c in [.2,1,3]:
                eps=c*lam**(g-2)
                val,tail=frozen_fraction(marks,[(1-eps)/g]*g+[eps/g]*g,lam,9)
                expected=(g-2)**2*c/(1+c*g**(g-2))
                self.assertLess(tail,1e-20)
                self.assertAlmostEqual((1-val)/lam**(g-2),expected,delta=.025)

    def test_reversal_covariance_invariance_exact(self):
        for g in range(3,8):
            s=sp.Matrix(cycle_marks(g)).T
            for eps in [sp.Rational(0),sp.Rational(1,100),sp.Rational(1,2)]:
                self.assertEqual((1-eps)*s*s.T/g+eps*(-s)*(-s).T/g,s*s.T/g)

    def test_invalid_parameters(self):
        for lam in [0,-1,float('nan')]:
            with self.assertRaises(ValueError): skellam_fraction(lam)
        with self.assertRaises(ValueError): ehrenfest_fraction(0,1)
        with self.assertRaises(ValueError): alias_expansion([(1.5,)],[F(1)])
        with self.assertRaises(ValueError): frozen_fraction([(0,)],[1],1)
        with self.assertRaises(ValueError): alias_expansion([(1,)],[F(1,2)])


if __name__ == '__main__':
    unittest.main(verbosity=2)
