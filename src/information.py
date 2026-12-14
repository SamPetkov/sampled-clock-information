"""Finite-resolution information: exact formulae and finite computations.

Analytical tail bounds are implemented, but floating-point arithmetic is not
interval-certified. Exact rational checks live in tests/test_information.py.
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from math import factorial, isfinite
from typing import Iterator, Sequence

import numpy as np
from scipy.linalg import expm
from scipy.special import ive
from scipy.stats import binom, poisson


def _positive(x: float, name: str) -> float:
    if not isfinite(x) or x <= 0:
        raise ValueError(f"{name} must be finite and positive")
    return float(x)


def _integer_marks(marks: Sequence[Sequence[int]]) -> tuple[tuple[int, ...], ...]:
    try:
        raw = tuple(tuple(v) for v in marks)
        if not raw or not raw[0] or len({len(v) for v in raw}) != 1:
            raise ValueError("marks must be nonempty vectors of one dimension")
        if any(isinstance(x, bool) or x != int(x) for v in raw for x in v):
            raise ValueError("marks must have integer coordinates")
        result = tuple(tuple(int(x) for x in v) for v in raw)
        if any(not any(v) for v in result):
            raise ValueError("zero-increment channels are not observed reactions")
        return result
    except (TypeError, OverflowError) as exc:
        raise ValueError("marks must have finite integer coordinates") from exc


def compositions(total: int, parts: int) -> Iterator[tuple[int, ...]]:
    if total < 0 or parts < 1:
        raise ValueError("total >= 0 and parts >= 1 are required")
    if parts == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, parts - 1):
                yield (first,) + rest


def skellam_fraction(lam: float, tol: float = 1e-13) -> tuple[float, float, int]:
    """F(lam), analytic truncation bound, cutoff. No Monte Carlo.

    Conditional Jensen and an exponential tilt give, for u > 0,
    E[score(D)^2 1_{|D|>H}]/lam <=
    2[cosh(u)+lam(cosh(u)-1)^2] exp(lam(cosh(u)-1)-u H).
    We use u=asinh(H/lam). This controls truncation, NOT roundoff.
    """
    lam = _positive(lam, "lam")
    if not 0 < tol < 1:
        raise ValueError("tol must lie in (0, 1)")
    h = max(2, int(np.ceil(np.sqrt(lam))))
    def remainder(h: int) -> float:
        z = h/lam
        c = z*z/(np.hypot(1,z)+1)
        log_bound = (np.log(2)+np.log1p(c+lam*c*c)
                     +lam*c-h*np.arcsinh(z))
        return float(np.exp(min(log_bound, 700)))
    while remainder(h) > tol:
        h += 1
    d = np.arange(h + 1)
    masses = ive(d, lam)
    next_masses = ive(d + 1, lam)
    live = masses > 0
    score = d[live] + lam * next_masses[live] / masses[live] - lam
    weights = np.where(d[live] == 0, 1.0, 2.0)
    val = float(np.sum(weights * masses[live] * score**2) / lam)
    if not live.all():
        raise FloatingPointError("Bessel underflow; increase precision")
    return val, remainder(h), h


def ehrenfest_fraction(omega: int, lam: float) -> float:
    """Exact binomial-convolution formula evaluated in floating point."""
    if not isinstance(omega, int) or omega < 1:
        raise ValueError("omega must be a positive integer")
    lam = _positive(lam, "lam")
    t = lam / omega
    p = -np.expm1(-2*t)/2
    dp_dt = np.exp(-2*t)
    if dp_dt == 0:
        return 0.0
    information_t = 0.0
    for n in range(omega + 1):
        u = np.arange(omega-n+1)
        v = np.arange(n+1)
        up, vp = binom.pmf(u, omega-n, p), binom.pmf(v, n, p)
        du = up * (u-(omega-n)*p)/(p*(1-p))
        dv = vp * (v-n*p)/(p*(1-p))
        masses = np.convolve(up, vp[::-1])
        deriv = dp_dt * (np.convolve(du, vp[::-1])
                         + np.convolve(up, dv[::-1]))
        live = masses > 0
        information_t += binom.pmf(n, omega, 0.5) * np.sum(
            deriv[live]**2/masses[live])
    return float(t*t*information_t/lam)


def gaussian_fraction(omega: int, lam: float) -> float:
    if not isinstance(omega, int) or omega < 1:
        raise ValueError("omega must be a positive integer")
    lam = _positive(lam, "lam")
    t = lam/omega
    r2 = np.exp(-4*t)
    return float(4*t*t*r2*(1+r2)/np.expm1(-4*t)**2/lam)


def alias_expansion(marks: Sequence[Sequence[int]],
                    probabilities: Sequence[Fraction],
                    max_order: int = 8) -> dict:
    """Find the first unequal-length fibre, with exact rational coefficient.

    A None order means ONLY that no alias was found up to max_order.
    It is not a no-loss certificate. For that, test row-space membership.
    """
    marks = _integer_marks(marks)
    ps = tuple(Fraction(p) for p in probabilities)
    if not marks or len(marks) != len(ps) or len({len(v) for v in marks}) != 1:
        raise ValueError("marks/probabilities have incompatible dimensions")
    if any(p <= 0 for p in ps) or sum(ps) != 1:
        raise ValueError("probabilities must be positive and sum to one")
    if max_order < 1:
        raise ValueError("max_order must be positive")
    dim = len(marks[0])
    first: dict[tuple[int, ...], int] = {}
    for k in range(max_order + 1):
        fibres: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
        for counts in compositions(k, len(marks)):
            d = tuple(sum(c*v[j] for c, v in zip(counts, marks))
                      for j in range(dim))
            b = Fraction(1)
            for c, p in zip(counts, ps):
                b *= p**c/factorial(c)
            fibres[d] += b
        conflicts = [(d, first[d], b) for d, b in fibres.items()
                     if d in first and first[d] != k]
        if conflicts:
            coefficient = sum((k-m)**2*b for _, m, b in conflicts)
            return {"order": k, "loss_power": k-1,
                    "coefficient": coefficient, "fibres": conflicts}
        for d in fibres:
            first.setdefault(d, k)
    return {"order": None, "checked_through": max_order}


def frozen_loss(marks: Sequence[Sequence[int]], probabilities: Sequence[float],
                lam: float, cutoff: int = 20) -> tuple[float, float]:
    """Missing FI fraction via count dynamic programming; return tail bound.

    Missing information uses the nonnegative pairwise variance identity,
    avoiding cancellation near full recovery. The tail error is bounded by
    E[(K+cutoff)^2 1_{K>cutoff}]/lam. This is an analytic bound for the
    truncation of missing information, not an interval arithmetic certificate.
    """
    lam = _positive(lam, "lam")
    marks = _integer_marks(marks)
    ps = np.asarray(probabilities, dtype=float)
    if len(marks) != len(ps) or not len(marks) or any(p <= 0 for p in ps):
        raise ValueError("invalid mark law")
    if not np.isclose(ps.sum(), 1, atol=1e-14, rtol=0):
        raise ValueError("probabilities must sum to one")
    if cutoff < 1 or len({len(v) for v in marks}) != 1:
        raise ValueError("invalid cutoff or dimensions")
    zero = (0,)*len(marks[0])
    dist = {zero: 1.0}
    groups: dict[tuple[int, ...], list[tuple[int, float]]] = defaultdict(list)
    for k in range(cutoff+1):
        w = poisson.pmf(k, lam)
        for d, pr in dist.items():
            groups[d].append((k, w*pr))
        if k < cutoff:
            nxt: dict[tuple[int, ...], float] = defaultdict(float)
            for d, pr in dist.items():
                for v, p in zip(marks, ps):
                    nxt[tuple(a+b for a,b in zip(d,v))] += pr*p
            dist = nxt
    missing = 0.0
    for pairs in groups.values():
        mass = sum(w for _,w in pairs)
        if mass == 0:
            continue
        missing += sum((k-l)**2*w*v for i,(k,w) in enumerate(pairs)
                       for l,v in pairs[i+1:])/mass
    tail = (lam**2*poisson.sf(cutoff-2,lam)
            + lam*poisson.sf(cutoff-1,lam))
    first = lam*poisson.sf(cutoff-1,lam)
    prob = poisson.sf(cutoff,lam)
    bound = (tail+2*cutoff*first+cutoff**2*prob)/lam
    return float(missing/lam), float(bound)


def frozen_fraction(marks: Sequence[Sequence[int]], probabilities: Sequence[float],
                    lam: float, cutoff: int = 20) -> tuple[float, float]:
    """Recovered fraction. Use frozen_loss directly when the loss is tiny."""
    loss, bound = frozen_loss(marks, probabilities, lam, cutoff)
    return 1.0-loss, bound


def cycle_marks(g: int) -> tuple[tuple[int, ...], ...]:
    if g < 2:
        raise ValueError("cycle length must be at least two")
    marks = []
    for j in range(g):
        v = [0]*g
        v[j] -= 1
        v[(j+1) % g] += 1
        marks.append(tuple(v))
    return tuple(marks)


def stirling2(n: int, k: int) -> int:
    table = [[0]*(k+1) for _ in range(n+1)]
    table[0][0] = 1
    for i in range(1,n+1):
        for j in range(1,min(i,k)+1):
            table[i][j] = table[i-1][j-1]+j*table[i-1][j]
    return table[n][k]


def cycle_coefficient(omega: int, g: int) -> Fraction:
    """Exact coefficient of lambda**(g-1) in population cycle loss."""
    if omega < 1 or g < 2:
        raise ValueError("omega >= 1 and g >= 2 are required")
    total, falling = Fraction(0), 1
    for m in range(1,min(omega,g)+1):
        falling *= omega-m+1
        total += Fraction(falling*g*factorial(m-1)*stirling2(g,m), g**m)
    return Fraction(g*g, factorial(g)*omega**g)*total


def cycle_return_exact(omega: int, g: int) -> Fraction:
    """Independent rational check: stationary g-step return probability."""
    if omega < 1 or g < 2:
        raise ValueError("omega >= 1 and g >= 2 are required")
    answer = Fraction(0)
    for state in compositions(omega, g):
        pi = Fraction(factorial(omega), g**omega)
        for x in state:
            pi /= factorial(x)
        dist = {state: Fraction(1)}
        for _ in range(g):
            nxt: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
            for x, p in dist.items():
                for j, count in enumerate(x):
                    if count:
                        y = list(x)
                        y[j] -= 1
                        y[(j+1)%g] += 1
                        nxt[tuple(y)] += p*Fraction(count,omega)
            dist = nxt
        answer += pi*dist.get(state,Fraction(0))
    return answer


def generator_fraction(embedded: np.ndarray, stationary: np.ndarray,
                       lam: float) -> float:
    """Independent matrix-exponential checker for a constant-rate CTMC."""
    lam = _positive(lam,"lam")
    q = np.asarray(embedded,dtype=float)-np.eye(len(embedded))
    p = expm(lam*q)
    deriv = q@p
    if p.min() < -1e-12:
        raise FloatingPointError("negative transition probability")
    live = p > 0
    terms = np.zeros_like(p)
    terms[live] = deriv[live]**2/p[live]
    return float(lam*np.dot(stationary,terms.sum(axis=1)))


def cycle_generator(rates: Sequence[float]) -> tuple[np.ndarray, np.ndarray]:
    """Generator and stationary law of a directed, possibly unequal-rate cycle."""
    rates = np.asarray(rates, dtype=float)
    if len(rates) < 2 or not np.all(np.isfinite(rates)) or np.min(rates) <= 0:
        raise ValueError("at least two finite positive rates are required")
    q = -np.diag(rates)
    for j, a in enumerate(rates):
        q[j, (j+1) % len(rates)] = a
    stationary = 1/rates
    stationary /= stationary.sum()
    return q, stationary


def variable_rate_fraction(rates: Sequence[float], t: float,
                           digits: int = 60) -> float:
    """High-precision matrix-exponential check of the holding-time loss.

    Uses mpmath rather than finite differences. The design time is fixed
    when the common rate parameter is differentiated. Not interval-certified.
    """
    import mpmath as mp
    _positive(t, "t")
    if len(rates) < 2 or any(not isfinite(a) or a <= 0 for a in rates):
        raise ValueError("at least two finite positive rates are required")
    with mp.workdps(digits):
        a = [mp.mpf(str(x)) for x in rates]
        time = mp.mpf(str(t))
        g = len(a)
        q = mp.zeros(g)
        for j in range(g):
            q[j,j] = -a[j]
            q[j,(j+1)%g] = a[j]
        norm = sum(1/x for x in a)
        pi = [1/x/norm for x in a]
        p = mp.expm(time*q)
        dp = q*p
        fi = sum(pi[i]*dp[i,j]**2/p[i,j]
                 for i in range(g) for j in range(g))
        abar = g/norm
        return float(time*fi/abar)
