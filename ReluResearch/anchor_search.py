"""Exact orbit probes for two-layer sums of anchored comparison gates on R^7.

Each gate takes one positive difference to an anchor and subtracts the
positive differences for any subset of the other five inputs before ReLU.
Permutation invariance of an orbit sum tests *every* gate of a given subset size,
including models with nonsymmetric output weights. No third-party dependencies.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from collections import Counter


def evaluate(point):
    anchor, candidate, *others = point
    margin = max(candidate - anchor, 0)
    gate_outputs = [margin]
    for other in others:
        margin -= max(other - anchor, 0)
        gate_outputs.append(max(margin, 0))
    return [1, anchor, *gate_outputs, max(point)]


def orbit_table(levels):
    totals = defaultdict(lambda: [0] * 9)
    for point in product(range(levels), repeat=7):
        signature = tuple(point.count(i) for i in range(levels))
        row = totals[signature]
        for j, value in enumerate(evaluate(point)):
            row[j] += value
    return totals


def eliminate(rows):
    """Return a rational linear combination zero on the features and nonzero on MAX."""
    pivots = {}
    for key in rows:
        row = list(map(Fraction, rows[key]))
        combination = {key: Fraction(1)}
        for col, (p, coefficients) in sorted(pivots.items()):
            ratio = row[col]
            if not ratio:
                continue
            row = [x - ratio * y for x, y in zip(row, p)]
            for k, c in coefficients.items():
                combination[k] = combination.get(k, 0) - ratio * c
        col = next((j for j, x in enumerate(row[:-1]) if x), None)
        if col is None:
            if row[-1]:
                return {k: v for k, v in combination.items() if v}, row[-1]
            continue
        scale = row[col]
        pivots[col] = ([x / scale for x in row], {k: v / scale for k, v in combination.items()})
    return {}, 0


def separator_probes(n):
    """A signed measure; integral weights reflect ordered, rather than unordered, pairs."""
    probes = Counter()

    def spike(terms):
        point = [0] * n
        for i, value in terms:
            point[i] = value
        return tuple(point)

    for i, j in permutations(range(n), 2):
        probes[spike(((i, 1), (j, -1)))] += 2
        probes[spike(((i, -1), (j, -1)))] -= 1
    for i in range(n):
        probes[spike(((i, -1),))] -= 4
        probes[spike(((i, 1),))] -= 2 * (n - 2)
    probes[(1,) * n] -= 6
    probes[(0,) * n] -= sum(probes.values())
    return probes


def gate(point, a, b, others):
    positive = max(0, point[b] - point[a])
    penalties = sum(max(0, point[j] - point[a]) for j in others)
    return max(0, positive - penalties)


def verify():
    probes = separator_probes(7)

    def pairing(feature):
        return sum(weight * feature(x) for x, weight in probes.items())

    count = 0
    for a, b in permutations(range(7), 2):
        others = sorted(set(range(7)) - {a, b})
        for k in range(6):
            for subset in combinations(others, k):
                assert pairing(lambda x: gate(x, a, b, subset)) == 0
                count += 1
    assert all(pairing(lambda x: x[j]) == 0 for j in range(7))
    assert pairing(lambda _: 1) == 0
    assert pairing(max) == 8
    # A perfectly valid integer ReLU feature outside the unit-competitor class.
    assert pairing(lambda x: gate(x, 0, 1, (2, 2))) == -2
    print(f"{len(probes)} distinct signed probes, {count} labeled gates; MAX7 pairs to 8")


if __name__ == "__main__":
    verify()
    for levels in (2, 3, 4):
        table = orbit_table(levels)
        cert, value = eliminate(table)
        print(f"{levels} levels: {len(table)} orbits")
        if cert:
            for key, coefficient in cert.items():
                print(key, coefficient, table[key])
            print("pairing with MAX7:", value)
            break
