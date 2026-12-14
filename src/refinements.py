"""Rare reversals and finite CTMC expansions.

The power-series checker uses exact rational matrix arithmetic and is
independent of the graph-coefficient derivation. It checks finite examples,
not the general theorem. Frozen-law numerical tails are analytically bounded;
floating-point roundoff is not interval-certified.
"""
from __future__ import annotations

from math import factorial, isfinite
from typing import Sequence
import sympy as sp
from information import cycle_marks, frozen_loss


def rare_reversal_loss(g: int, lam: float, epsilon: float,
                       cutoff: int = 11) -> tuple[float, float]:
    if not isinstance(g, int) or g < 3:
        raise ValueError('g must be an integer at least 3')
    if not isfinite(epsilon) or not 0 <= epsilon < 1:
        raise ValueError('epsilon must lie in [0,1)')
    marks = cycle_marks(g)
    probabilities = [(1-epsilon)/g]*g
    if epsilon:
        marks += tuple(tuple(-x for x in v) for v in marks)
        probabilities += [epsilon/g]*g
    return frozen_loss(marks, probabilities, lam, cutoff)


def reversal_leading(g: int, lam: float, epsilon: float) -> float:
    """Uniform two-parameter leading loss; derivative does NOT vary epsilon."""
    if not isinstance(g, int) or g < 3:
        raise ValueError('g must be an integer at least 3')
    if not isfinite(lam) or lam <= 0:
        raise ValueError('lambda must be positive and finite')
    if not isfinite(epsilon) or not 0 <= epsilon < 1:
        raise ValueError('epsilon must lie in [0,1)')
    a = lam**(g-2)
    denominator = a + g**(g-2)*epsilon
    mixed = (g-2)**2*epsilon*a/denominator if denominator else 0.0
    return 4*epsilon*lam/g + g**(2-g)*lam**(g-1) + mixed


def reversal_phase(g: int, alpha: float, c: float = 1.0) -> tuple[float, float]:
    """Power and coefficient along epsilon=c lambda**alpha, alpha>0.

    At exact equality of powers, all relevant positive contributions add.
    Inputs should encode phase boundaries exactly (e.g. integers or halves).
    """
    if g < 3 or not isfinite(alpha) or alpha <= 0 or not isfinite(c) or c <= 0:
        raise ValueError('g>=3, alpha>0 and c>0 are required')
    if alpha < g-2:
        mixed_power, mixed_coefficient = g-2, (g-2)**2/g**(g-2)
    elif alpha == g-2:
        mixed_power = g-2
        mixed_coefficient = (g-2)**2*c/(1+c*g**(g-2))
    else:
        mixed_power, mixed_coefficient = alpha, (g-2)**2*c
    terms = [(alpha+1,4*c/g), (g-1,g**(2-g)),
             (mixed_power,mixed_coefficient)]
    power = min(x for x,_ in terms)
    coefficient = sum(y for x,y in terms if x == power)
    return power, coefficient


def rational_generator(off_diagonal: Sequence[Sequence]) -> sp.Matrix:
    """Build a generator from nonnegative rational off-diagonal rates."""
    b = sp.Matrix(off_diagonal).applyfunc(sp.Rational)
    if b.rows != b.cols or b.rows < 2:
        raise ValueError('a square matrix with at least two states is required')
    if any(b[i,j] < 0 for i in range(b.rows) for j in range(b.cols)):
        raise ValueError('rates must be nonnegative')
    if any(b[i,i] != 0 for i in range(b.rows)):
        raise ValueError('input diagonal must be zero')
    q = b.copy()
    for i in range(b.rows):
        q[i,i] = -sum(b[i,j] for j in range(b.cols))
    stationary_distribution(q)  # also checks irreducibility
    return q


def stationary_distribution(q: sp.Matrix) -> sp.Matrix:
    """Exact stationary column vector of an irreducible rational generator."""
    q = sp.Matrix(q)
    n = q.rows
    if n < 2 or n != q.cols or q*sp.ones(n,1) != sp.zeros(n,1):
        raise ValueError('invalid generator dimensions or row sums')
    if any(q[i,j] < 0 for i in range(n) for j in range(n) if i != j):
        raise ValueError('off-diagonal rates must be nonnegative')
    for start in range(n):
        reached, frontier = {start}, [start]
        while frontier:
            i = frontier.pop()
            for j in range(n):
                if i != j and q[i,j] > 0 and j not in reached:
                    reached.add(j); frontier.append(j)
        if len(reached) != n:
            raise ValueError('the generator must be irreducible')
    null = q.T.nullspace()
    if len(null) != 1:
        raise ValueError('stationary distribution is not unique')
    pi = null[0]/sum(null[0])
    if any(x <= 0 for x in pi):
        raise ValueError('stationary distribution is not strictly positive')
    return pi


def graph_loss_coefficients(q: sp.Matrix) -> dict:
    """Exact A2, A3, and holding coefficient H; A3 applies only when A2=0."""
    q = sp.Matrix(q)
    pi = stationary_distribution(q)
    n = q.rows
    a = [-q[i,i] for i in range(n)]
    b = q + sp.diag(*a)
    b2, b3 = b*b, b*b*b
    activity = sum(pi[i]*a[i] for i in range(n))
    A2 = sum(pi[i]*(4*b2[i,i] + sum(b2[i,j] for j in range(n)
                 if i != j and b[i,j] > 0))/2 for i in range(n))
    H = sum(pi[i]*b[i,j]*(a[i]-a[j])**2/12
            for i in range(n) for j in range(n) if i != j)
    A3 = None
    if A2 == 0:
        A3 = sp.Rational(0)
        for i in range(n):
            for j in range(n):
                m = 0 if i == j else 1 if b[i,j] > 0 else 2 if b2[i,j] > 0 else 3
                if m < 3:
                    A3 += pi[i]*(3-m)**2*b3[i,j]/6
    return dict(activity=activity, A2=A2, A3=A3, holding=H)


def missing_series(q: sp.Matrix, order: int = 4) -> tuple:
    """Exact Taylor coefficients of full minus endpoint log-clock information.

    Computes t**2 * sum pi_i [(Q exp(tQ))_ij]**2 / exp(tQ)_ij by
    formal power-series division, rather than enumerating path aliases.
    The output is coefficient[n] for n=0,...,order.
    """
    q = sp.Matrix(q)
    if order < 2:
        raise ValueError('order must be at least 2')
    pi = stationary_distribution(q)
    n = q.rows
    max_power = order+n+1
    powers, current = [sp.eye(n)], sp.eye(n)
    for k in range(1,max_power+1):
        current = current*q
        powers.append(current/factorial(k))
    fi = [sp.Rational(0)]*(order+1)
    for i in range(n):
        for j in range(n):
            p = [mat[i,j] for mat in powers]
            d = next(k for k,x in enumerate(p) if x != 0)
            numerator = [sp.Rational(0)]*(d+order+1)
            for s in range(2,len(numerator)):
                numerator[s] = sum(k*p[k]*(s-k)*p[s-k] for k in range(1,s)
                                   if k < len(p) and s-k < len(p))
            quotient = [sp.Rational(0)]*(order+1)
            for k in range(order+1):
                rhs = numerator[d+k]
                rhs -= sum(p[d+j]*quotient[k-j] for j in range(1,k+1))
                quotient[k] = rhs/p[d]
                fi[k] += pi[i]*quotient[k]
    full = [sp.Rational(0)]*(order+1)
    full[1] = sum(-pi[i]*q[i,i] for i in range(n))
    return tuple(sp.factor(full[k]-fi[k]) for k in range(order+1))


def cycle_q(rates: Sequence) -> sp.Matrix:
    n = len(rates)
    if n < 3:
        raise ValueError('use at least three states for directed cycle tests')
    b = sp.zeros(n)
    for i,a in enumerate(rates):
        b[i,(i+1)%n] = sp.Rational(a)
    return rational_generator(b)
