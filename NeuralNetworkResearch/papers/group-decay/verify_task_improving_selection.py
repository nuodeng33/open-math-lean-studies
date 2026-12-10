"""Exact finite checks for the S5 selection proof. Run with Python 3."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations


GROUP = list(permutations(range(5)))
ORDER = len(GROUP)
INDEX = {p: i for i, p in enumerate(GROUP)}
MUL = [[INDEX[tuple(p[j] for j in q)] for q in GROUP] for p in GROUP]
KAPPA = Fraction(5265, 84938)


def even(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i + 1:]) % 2 == 0


def fixed(p, count=5):
    return sum(p[i] == i for i in range(count))


def characters(p):
    """Trivial, sign, standard, sign*standard, (3,2), sign*(3,2), wedge^2 std."""
    sign = 1 if even(p) else -1
    standard = fixed(p) - 1
    fixed_pairs = sum({p[i], p[j]} == {i, j} for i, j in combinations(range(5), 2))
    two_subset = fixed_pairs - 1 - standard
    p_squared = tuple(p[j] for j in p)
    wedge = (standard**2 - (fixed(p_squared) - 1)) // 2
    return (1, sign, standard, sign * standard, two_subset, sign * two_subset, wedge)


POINT = [frozenset(j for j, p in enumerate(GROUP) if p[i] == i) for i in range(5)]
PARITY = frozenset(j for j, p in enumerate(GROUP) if even(p))
PAIR = frozenset(j for j, p in enumerate(GROUP) if {p[0], p[1]} == {0, 1})


def cosets(subgroup):
    left = {frozenset(MUL[s][u] for u in subgroup) for s in range(ORDER)}
    right = {frozenset(MUL[u][s] for u in subgroup) for s in range(ORDER)}
    return left, right


def mass(weights, indices):
    return Fraction(sum(weights[i] for i in indices), sum(weights))


def check_family(weights, subgroup, kappa):
    q = Fraction(len(subgroup), ORDER)
    d = ORDER // len(subgroup)
    root = {2: 1, 5: 2, 10: 3}[d]
    inside = mass(weights, subgroup)
    assert 1 - inside == kappa * d * root
    left, right = cosets(subgroup)
    assert len(left) == len(right) == d
    least = min(mass(weights, j) for j in left | right if j != subgroup)
    assert least > q * (1 - inside)
    double = {frozenset(MUL[u][i] for i in j for u in subgroup) for j in left}
    for piece in double:
        expected = inside / len(subgroup) if piece == subgroup else (1 - inside) / (ORDER - len(subgroup))
        assert mass(weights, piece) == len(piece) * expected
    return least


def check_characters():
    table = [characters(p) for p in GROUP]
    assert table[0] == (1, 1, 4, 4, 5, 5, 6)
    for i in range(7):
        for j in range(7):
            assert sum(v[i] * v[j] for v in table) == ORDER * (i == j)
    for subgroup, expected in [(PARITY, (0, 1)), (POINT[0], (0, 2)), (PAIR, (0, 2, 4))]:
        dimensions = [Fraction(sum(table[j][i] for j in subgroup), len(subgroup)) for i in range(7)]
        assert dimensions == [int(i in expected) for i in range(7)]


def check_perfect_pair():
    assert 0 < KAPPA < Fraction(2, 25)
    for z, expected in [(Fraction(9, 5), Fraction(37503, 104303)),
                        (Fraction(2), Fraction(65, 163))]:
        w = [z**fixed(p) for p in GROUP]
        assert mass(w, POINT[0]) == expected
    assert Fraction(37503, 104303) < 1 - 10*KAPPA < Fraction(65, 163)
    assert max(fixed(p) for p in GROUP[1:]) == 3
    for subgroup in POINT:
        left, right = cosets(subgroup)
        histograms = {tuple(sorted(Counter(fixed(GROUP[i]) for i in cell).items()))
                      for cell in left | right if cell != subgroup}
        assert len(histograms) == 1  # coefficientwise equality for every positive boost
    w = [2**fixed(p, 4) * (568 if even(p) else 81) for p in GROUP]
    for subgroup in POINT[:4]:
        assert check_family(w, subgroup, KAPPA) == Fraction(12331, 84938)
    check_family(w, PARITY, KAPPA)
    assert max(w[1:]) < w[0]
    assert mass(w, POINT[4]) == Fraction(22310, 84938) < 1 - 10*KAPPA
    for k in range(6):
        signed = sum((1 if even(p) else -1) for p in GROUP if fixed(p) == k)
        assert signed == (4, -15, 20, -10, 0, 1)[k]  # coefficients of (z-1)^4 (z+4)
    assert Fraction(19, 40) > 2*KAPPA
    assert sum(Fraction((5*fixed(p, 4) - 4)**2, 25*ORDER) for p in GROUP) == Fraction(19, 25)
    print("PASS perfect pair: common decay, exact coset masses, positive margins, descending dormant directions")


def check_empirical_pair():
    for subgroup, boost, expected, ties in [(POINT[0], 36, Fraction(147, 2000), 12),
                                            (PAIR, 21, Fraction(343, 3000), 6)]:
        w = [(49 if i in PARITY else 1) * (boost if i in subgroup else 1) for i in range(ORDER)]
        for family in [PARITY, subgroup]:
            check_family(w, family, Fraction(1, 100))
        assert mass(w, [0]) == expected > Fraction(1, ORDER)
        assert w.count(max(w)) == ties and w[0] == max(w)
        dormant_point = POINT[1] if subgroup == POINT[0] else POINT[2]
        expected_dormant = Fraction(5850, 24000) if subgroup == POINT[0] else Fraction(2600, 9000)
        assert mass(w, dormant_point) == expected_dormant < Fraction(9, 10)
    print("PASS empirical pair: exact probabilities, ties, double averages, slopes and dormant descent")


def check_s3_corollary():
    group = list(permutations(range(3)))
    point = [p for p in group if p[0] == 0]
    parity = [p for p in group if even(p)]
    delta = [group[0]]
    for subgroup, expected in [(parity, (1, 0)), (point, (0, 1)), (delta, (1, 2))]:
        d = len(group) // len(subgroup)
        assert d**2 <= 100 and Fraction(d**4, 100**2) < d - 1
        sign = sum(1 if even(p) else -1 for p in subgroup)
        standard = sum(sum(i == value for i, value in enumerate(p)) - 1 for p in subgroup)
        assert (Fraction(sign, len(subgroup)), Fraction(standard, len(subgroup))) == expected
    assert [Fraction(d**2, len(group) - 1) for d in (1, 2)] == [Fraction(1, 5), Fraction(4, 5)]
    print("PASS S3: positive boosts for all three subgroups, four selection outcomes, exact purity fractions")


if __name__ == "__main__":
    check_characters()
    print("PASS character table orthogonality and subgroup fixed-space dimensions")
    check_perfect_pair()
    check_empirical_pair()
    check_s3_corollary()
