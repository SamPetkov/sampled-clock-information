"""Small exact checks for the stationary axial Ehrenfest observation.

Uses rational probabilities and stdlib arithmetic.  These checks verify the
enumerated finite identities; they do not certify the asymptotic theorem.
"""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb
import json


def axial_law(population, probability):
    law = defaultdict(lambda: defaultdict(Q))
    for count in range(population + 1):
        binomial = Q(comb(population, count)) * probability**count * (1 - probability)**(population - count)
        for difference in range(-count, count + 1, 2):
            difference_probability = Q(comb(count, (count + difference) // 2), 2**count)
            complement = population - count
            for total in range(-complement, complement + 1, 2):
                total_probability = Q(comb(complement, (complement + total) // 2), 2**complement)
                law[(total, difference)][count] += binomial * difference_probability * total_probability
    return law


def check(population, probability):
    law = axial_law(population, probability)
    variance_scale = population * probability
    complement_scale = population * (1 - probability)
    odds = probability / (1 - probability)
    assert sum(sum(weights.values()) for weights in law.values()) == 1
    observed_information = Q(0)
    quadratic_information = Q(0)
    second_difference = Q(0)
    fourth_difference = Q(0)
    second_total = Q(0)
    fourth_total = Q(0)
    mixed_fourth = Q(0)
    for (total, difference), weights in law.items():
        mass = sum(weights.values())
        assert (total + difference - population) % 2 == 0
        centered_mean = sum((count - variance_scale) * weight for count, weight in weights.items()) / mass
        centered_second = sum((count - variance_scale)**2 * weight for count, weight in weights.items()) / mass
        assert 2 * variance_scale / (1 - probability) * centered_mean + (1 - odds**2) * centered_second == difference**2 - odds**2 * total**2
        for count, weight in weights.items():
            next_weight = weights.get(count + 2, Q(0))
            assert next_weight * ((count + 2)**2 - difference**2) == odds**2 * ((population - count)**2 - total**2) * weight
        observed_score = centered_mean / (1 - probability)
        gaussian_score = (Q(difference**2) / variance_scale - 1 - odds * (Q(total**2) / complement_scale - 1)) / 2
        observed_information += mass * observed_score**2
        quadratic_information += mass * gaussian_score**2
        second_difference += mass * difference**2
        fourth_difference += mass * difference**4
        second_total += mass * total**2
        fourth_total += mass * total**4
        mixed_fourth += mass * total**2 * difference**2
    assert second_difference == variance_scale
    assert fourth_difference == 3 * variance_scale**2 + variance_scale * (1 - 3 * probability)
    assert second_total == complement_scale
    assert fourth_total == 3 * complement_scale**2 + complement_scale * (-2 + 3 * probability)
    assert mixed_fourth == variance_scale * complement_scale * (1 - Q(1, population))
    gaussian_formula = (2 + (1 - 3 * probability) / variance_scale + odds**2 * (2 + (-2 + 3 * probability) / complement_scale) + 2 * odds / population) / 4
    assert quadratic_information == gaussian_formula
    projection_lower = variance_scale / (2 * variance_scale + 1 - 3 * probability)
    assert observed_information >= projection_lower
    assert observed_information <= variance_scale / (1 - probability)
    return {
        "population": population,
        "probability": str(probability),
        "support_points": len(law),
        "log_p_information_exact": str(observed_information),
        "projection_lower_exact": str(projection_lower),
        "quadratic_score_information_exact": str(quadratic_information),
        "status": "PASS",
    }


def main():
    if not __debug__:
        raise RuntimeError("Exact identity checks require assertions; optimized Python is unsupported.")
    cases = [check(population, probability) for population in (1, 2, 3, 4, 8, 12, 16) for probability in (Q(1, 100), Q(1, 10), Q(1, 4))]
    print(json.dumps({"kind": "exact_finite_identity_checks", "cases": cases, "case_count": len(cases), "status": "PASS", "scope": "Finite rational checks only; no asymptotic proof or numerical interval certification."}, indent=2))


if __name__ == "__main__":
    main()
