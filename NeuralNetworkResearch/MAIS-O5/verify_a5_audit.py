"""Finite exact checks for the A5 audit. Run with Python 3, no dependencies."""

from fractions import Fraction
from itertools import combinations, permutations, product


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(perm):
    return tuple(perm.index(i) for i in range(len(perm)))


def sign(perm):
    inversions = sum(a > b for a, b in combinations(perm, 2))
    return (-1) ** inversions


def standard(perm):
    return sum(a == b for a, b in enumerate(perm)) - 1


def check_s3():
    group = list(permutations(range(3)))
    g = len(group)
    identity = group[0]
    for take_sign, take_standard in product((False, True), repeat=2):
        if not take_sign and not take_standard:
            continue
        squared_norm = 0
        pairings = [0, 0]
        for a, b, c in product(group, repeat=3):
            h = (int(a == identity) + int(b == identity)) ** 2
            w = take_sign * sign(c) + take_standard * standard(c)
            f = h * w
            abc = compose(compose(a, b), inverse(c))
            squared_norm += f * f
            for j, character in enumerate((sign, standard)):
                pairings[j] += f * character(abc)
        assert squared_norm == g * (2 * g + 14) * (take_sign + take_standard)
        assert pairings == [2 * g * take_sign, 2 * g * take_standard]

    # Check every balanced sign rectangle, without assuming its shape first.
    cosets = []
    for aa, bb in product(combinations(group, 3), repeat=2):
        products = {compose(a, b) for a, b in product(aa, bb)}
        if len(products) == 3:
            cosets.append((aa, bb))
            for subset in (aa, bb, products):
                assert len({sign(x) for x in subset}) == 1
    assert len(cosets) == 4


def check_c3_pair():
    # chi + conjugate(chi) is the integer-valued character (2,-1,-1).
    # Its two individual squared correlations coincide by reality.
    g = 3
    character_sum = (2, -1, -1)
    squared_norm = 0
    paired = 0
    for a, b, c in product(range(g), repeat=3):
        f = (int(a == 0) + int(b == 0)) ** 2 * character_sum[c]
        squared_norm += f * f
        paired += f * character_sum[(a + b - c) % g]
    assert squared_norm == 2 * g * (2 * g + 14)
    assert paired == 4 * g
    b_squared = Fraction(paired * paired, 2 * squared_norm * g**3)
    assert b_squared == Fraction(4, g**2 * (2 * g + 14))


def check_critical_ray():
    # Work over rationals with sqrt(2)*h scaled out of the u-gradient and
    # h scaled out of the w-gradient. T is the coset mean tanh(2sqrt(2)h^2).
    for t in (Fraction(0), Fraction(1, 3), Fraction(9, 10)):
        tie_slope = (1 - t) / 2
        g = 6
        for a in (-1, 1):
            directional_sum = 0
            for b in (-1, 1):
                both_positive = a == b == 1
                slope = 1 if both_positive else tie_slope if a != b else 0
                average_sign = t if both_positive else 0
                directional_sum += slope * (average_sign - a * b)
            grad_u = Fraction(directional_sum, 2 * g)
            assert grad_u == -a * (1 - t) / (4 * g)
        for c in (-1, 1):
            prob = (1 + c * t) / g
            correct_frequency = Fraction(2, g) if c == 1 else 0
            grad_w = (prob - correct_frequency) / 2
            assert grad_w == -c * (1 - t) / (2 * g)


if __name__ == "__main__":
    check_s3()
    check_c3_pair()
    check_critical_ray()
    assert 2 * 200**2 < 511**2
    print("PASS: S3 quadratic projections and sign rectangles, C3 conjugate pair, "
          "critical sign-ray gradients, explicit finite-cutoff inequality")
