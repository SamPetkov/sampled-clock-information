"""Exact and numerical checks of finite examples."""
from pathlib import Path
import sys
import unittest
from itertools import product
from fractions import Fraction
import sympy as sp

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from information import frozen_fraction, frozen_loss
from refinements import (rare_reversal_loss, reversal_leading, reversal_phase,
    rational_generator, graph_loss_coefficients, missing_series, cycle_q,
    stationary_distribution)


class RefinementTests(unittest.TestCase):
    def test_direct_loss_avoids_subtractive_cancellation(self):
        loss, tail = rare_reversal_loss(5,1e-5,0,10)
        expected = 5**-3*1e-20
        self.assertAlmostEqual(loss/expected,1,delta=1e-5)
        self.assertLess(tail,expected*1e-10)
        # Subtracting the recovered fraction would round this loss to zero.
        self.assertEqual(1.0-(1.0-loss),0.0)

    def test_uniform_reversal_grid(self):
        for g in [3,4,5]:
            for lam,eps in product([.003,.01,.03],[0,1e-9,1e-5,.003,.03]):
                with self.subTest(g=g,lam=lam,epsilon=eps):
                    loss,tail=rare_reversal_loss(g,lam,eps,10)
                    approx=reversal_leading(g,lam,eps)
                    # The constant below is a finite-grid regression tolerance,
                    # not a rigorous constant for the asymptotic theorem.
                    self.assertLess(abs(loss/approx-1),3*(lam+eps))
                    self.assertLess(tail/approx,1e-10)

    def test_four_cycle_phase_coefficients(self):
        expected=[(.5,1.5,1),(1,2,1.25),(1.5,2,.25),
                  (2,2,4/17),(2.5,2.5,4),(3,3,65/16),(3.5,3,1/16)]
        for alpha,power,coefficient in expected:
            self.assertEqual(reversal_phase(4,alpha),(power,coefficient))

    def test_four_cycle_phase_numerical(self):
        # Small lambda suppresses slow lambda**0.5 corrections at boundaries.
        lam=1e-6
        for alpha in [.5,1,1.5,2,2.5,3,3.5]:
            with self.subTest(alpha=alpha):
                loss,tail=rare_reversal_loss(4,lam,lam**alpha,10)
                power,coef=reversal_phase(4,alpha)
                self.assertAlmostEqual(loss/(coef*lam**power),1,delta=.08)
                self.assertLess(tail/(coef*lam**power),1e-10)

    def test_phase_exponent_formula(self):
        for g in [3,4,5,7]:
            for alpha in [.25,.5,1,1.5,2,2.5,3,3.5,4,5,6,7]:
                beta,_=reversal_phase(g,alpha,.7)
                self.assertEqual(beta,min(1+alpha,max(alpha,g-2),g-1))

    def test_affinity_threshold_scaling(self):
        g,lam=4,1e-6
        for c in [0,.2,1,3]:
            loss,tail=rare_reversal_loss(g,lam,c*lam**(g-1),10)
            predicted=g**(2-g)+(g-2)**2*c
            self.assertAlmostEqual(loss/lam**(g-1),predicted,delta=.02)
            self.assertLess(tail,1e-30)

    def test_exact_triangle_alias_plus_holding(self):
        q=cycle_q([1,2,3]); c=graph_loss_coefficients(q)
        self.assertEqual(c['A2'],0)
        self.assertEqual(c['A3'],9)
        self.assertEqual(c['holding'],sp.Rational(3,11))
        self.assertEqual(missing_series(q,3),(0,0,0,sp.Rational(102,11)))

    def test_exact_all_three_state_supports(self):
        edges=[(i,j) for i in range(3) for j in range(3) if i!=j]
        checked=0
        for mask in range(1,1<<6):
            b=sp.zeros(3)
            for k,(i,j) in enumerate(edges):
                if mask & (1<<k):
                    b[i,j]=1+(k%3)
            try:
                q=rational_generator(b)
            except ValueError:
                continue
            checked+=1
            with self.subTest(mask=mask):
                c=graph_loss_coefficients(q); series=missing_series(q,3)
                self.assertEqual(series[:2],(0,0))
                self.assertEqual(series[2],c['A2'])
                if c['A2']==0:
                    self.assertEqual(series[3],c['A3']+c['holding'])
        self.assertEqual(checked,18)

    def test_three_step_shortcut(self):
        b=sp.zeros(6)
        for i in range(6): b[i,(i+1)%6]=1
        b[0,3]=2
        q=rational_generator(b); c=graph_loss_coefficients(q)
        self.assertEqual(c['A2'],0)
        self.assertGreater(c['A3'],0)
        self.assertEqual(missing_series(q,3)[3],c['A3']+c['holding'])

    def test_two_step_shortcut_without_return(self):
        b=sp.zeros(5)
        for i in range(5): b[i,(i+1)%5]=1
        b[0,2]=1
        q=rational_generator(b); c=graph_loss_coefficients(q)
        self.assertEqual(sum((b*b)[i,i] for i in range(5)),0)
        self.assertGreater(c['A2'],0)
        self.assertEqual(missing_series(q,3)[2],c['A2'])

    def test_same_length_diamond_has_no_count_loss_through_cubic(self):
        for split in [False,True]:
            b=sp.zeros(5)
            b[0,1]=b[0,2]=sp.Rational(1,2) if split else 1
            b[1,3]=b[2,3]=b[3,4]=b[4,0]=1
            q=rational_generator(b); c=graph_loss_coefficients(q)
            self.assertEqual(c['A2'],0);self.assertEqual(c['A3'],0)
            self.assertEqual(missing_series(q,3)[3],c['holding'])
            self.assertEqual(c['holding']==0,split)

    def test_constant_cycles_exact_higher_order(self):
        for g in range(3,7):
            q=cycle_q([1]*g)
            coefficients=missing_series(q,g)
            self.assertEqual(coefficients[:g],(0,)*g)
            self.assertEqual(coefficients[g],sp.Rational(g*g,sp.factorial(g)))

    def test_nonconstant_cycles_have_holding_floor(self):
        for g in range(4,8):
            q=cycle_q(list(range(1,g+1)))
            c=graph_loss_coefficients(q)
            self.assertEqual(c['A2'],0);self.assertEqual(c['A3'],0)
            self.assertGreater(c['holding'],0)
            self.assertEqual(missing_series(q,3)[3],c['holding'])

    def test_ehrenfest_coefficient_from_general_generator(self):
        for omega in range(1,9):
            b=sp.zeros(omega+1)
            for i in range(omega+1):
                if i<omega: b[i,i+1]=omega-i
                if i: b[i,i-1]=i
            q=rational_generator(b)
            c=graph_loss_coefficients(q)
            self.assertEqual(c['activity'],omega)
            self.assertEqual(c['A2'],omega*(omega+1))
            self.assertEqual(c['holding'],0)
            self.assertEqual(missing_series(q,2)[2],omega*(omega+1))

    def test_gaussian_channel_clock_information_exact(self):
        # For N(mu,mu), eta=log(lambda) gives mu + 1/2 by direct
        # expectation of the score polynomial against a standard normal.
        z,mu=sp.symbols('z mu',real=True,positive=True)
        score=sp.sqrt(mu)*z+(z*z-1)/2
        polynomial=sp.Poly(sp.expand(score**2),z)
        moments={0:1,1:0,2:1,3:0,4:3}
        fi=sum(coef*moments[monom[0]] for monom,coef in polynomial.terms())
        self.assertEqual(sp.simplify(fi),mu+sp.Rational(1,2))

    def test_invalid_refinement_inputs(self):
        for eps in [-.1,1,float('nan')]:
            with self.assertRaises(ValueError): reversal_leading(4,.1,eps)
        with self.assertRaises(ValueError): rare_reversal_loss(2,.1,.01)
        with self.assertRaises(ValueError): rational_generator([[0,1],[0,0]])
        with self.assertRaises(ValueError): rational_generator([[1,1],[1,0]])
        with self.assertRaises(ValueError): reversal_phase(4,0)

if __name__=='__main__':
    unittest.main(verbosity=2)
