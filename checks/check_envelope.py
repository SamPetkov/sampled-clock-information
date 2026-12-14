"""Exact finite checks of two alias laws and the Ehrenfest information envelope."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial

from check_exact import check


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def first_alias(marks):
    """Enumerate equal-probability words up to length three."""
    first = {}
    for k in range(4):
        counts = Counter()
        for word in product(marks, repeat=k):
            displacement = (sum(x for x, _ in word), sum(y for _, y in word))
            counts[displacement] += 1
        mass = sum((k - first[d])**2 * count
                   for d, count in counts.items() if d in first)
        if mass:
            return k, Q(mass, len(marks)**k * factorial(k))
        first.update(dict.fromkeys(counts, k))
    raise ArithmeticError("No unequal-length alias through length three")


def moments(marks):
    return [Q(sum(x**i * y**j for x, y in marks), len(marks))
            for i, j in [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]]


def endpoints(n, p):
    """Return the count kernel and its t derivative, where p=(1-exp(-2t))/2."""
    rho = 1 - 2*p
    kernel = [[Q(0)] * (n + 1) for _ in range(n + 1)]
    derivative = [[Q(0)] * (n + 1) for _ in range(n + 1)]
    for i in range(n + 1):
        for up in range(n - i + 1):
            for down in range(i + 1):
                j = i + up - down
                f = up + down
                mass = comb(n - i, up) * comb(i, down) * p**f * (1 - p)**(n - f)
                kernel[i][j] += mass
                derivative[i][j] += mass * rho * (f/p - (n - f)/(1 - p))
        require(sum(kernel[i]) == 1, "Transition mass")
        require(sum(derivative[i]) == 0, "Derivative row sum")
    return kernel, derivative


def check_envelope(n, p):
    kernel, derivative = endpoints(n, p)
    info = Q(0)
    for i in range(n + 1):
        pi = Q(comb(n, i), 2**n)
        for j in range(n + 1):
            # Independently differentiate by the backward equation dP/dt = QP.
            value = -n * kernel[i][j]
            if i:
                value += i * kernel[i - 1][j]
            if i < n:
                value += (n - i) * kernel[i + 1][j]
            require(value == derivative[i][j], "Generator derivative")
            info += pi * value**2 / kernel[i][j]
    rho = 1 - 2*p
    log_p_info = Q(check(n, p)["log_p_information_exact"])
    require(info == log_p_info * (rho/p)**2, "Axial and endpoint calculations")

    # Divide all terms by t to eliminate logarithms. Then R_n(nt)/t = info/n.
    z = 1 / rho**2
    lower = 4*(z + 1) / ((z - 1) * (n * (z - 1) + 2))
    gaussian = 4*(z + 1) / (n * (z - 1)**2)
    require(lower <= info/n < gaussian, "Gaussian envelope")
    require(info/n <= 4/(z - 1), "Labelled-particle bound")
    if n == 1:
        require(info == lower == 4/(z - 1), "One-particle equality")
    return info/n


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the axial assertions are checked.")
    a = [(1, 0), (0, 1), (-1, -1)]
    b = a + [(-x, -y) for x, y in a]
    require(moments(a) == moments(b) == [0, 0, Q(2, 3), Q(1, 3), Q(2, 3)], "Moments")
    require(first_alias(a) == (3, Q(1, 3)), "Alias A")
    require(first_alias(b) == (2, Q(1, 2)), "Alias B")
    print("A has depth 3 and coefficient 1/3. B has depth 2 and coefficient 1/2.")
    count = 0
    for n in (1, 2, 3, 4, 8, 12, 16):
        for p in (Q(1, 100), Q(1, 10), Q(1, 4)):
            answer = check_envelope(n, p)
            if p == Q(1, 4) and n <= 3:
                print(f"n={n} p={p} R_n(nt)/t={answer}")
            count += 1
    print(f"PASS {count} exact endpoint and axial comparisons")


if __name__ == "__main__":
    main()
