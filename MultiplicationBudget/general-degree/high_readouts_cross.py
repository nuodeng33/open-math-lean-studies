"""Independent replay for the high-projection tilt count.

Use literal truncation dimensions and independent reverse propagation at
fixed integer controls. Does not import either dynamic-programming code.
"""

from collections import Counter
from itertools import combinations_with_replacement
from random import Random


def transitions(S, allowance):
    k = len(S) - 1
    pairs = list(combinations_with_replacement(sorted(S, reverse=True), 2))
    heads = [(x, y) for x, y in pairs if x + y in S]
    for a, b in pairs:
        c = sum((x > a) + (x > b) for x in S)
        if c > allowance:
            continue
        pairset = {(x, y) for x, y in pairs if x <= a and y <= b}
        oldset = {(x, y) for x, y in pairs if any(x <= i and y <= j for i, j in heads)}
        E = [x + y for x, y in pairset]
        U = [x + y for x, y in oldset | pairset]
        rho = min(
            min(
                h + sum(x > h for x in U) - len(S),
                h - sum(x <= h for x in S) + sum(x > h for x in E),
            )
            for h in range(1, max(U) + 1)
        )
        direct = a + b not in S
        for z in [a + b] if direct else range(1, a + b):
            if z in S:
                continue
            if (
                not direct
                and a + b == max(S)
                and sum(x + y == a + b for x, y in heads) == 1
            ):
                pa = max((i for i in S if i < a), default=0)
                pb = max((i for i in S if i < b), default=0)
                if z > max(a + pb, b + pa):
                    continue
            if z not in U and all(U.count(x) == 1 for x in U if x > z):
                continue
            low = max(
                sum((b + i <= r) + (a + i <= r) + (i <= r) for i in S) - r
                for r in range(z)
            )
            holes = {
                v
                for x, y in ((a, b), (b, a))
                for i in S
                if i < y and (v := x + i) > z and v not in S
            }
            price = min(
                z - 1 - sum(x < z for x in S),
                2 * k - c - len(holes) - low,
                rho - 1 - len({v for v in E if v > z and v not in S}),
            )
            old = sorted(S, reverse=True)
            if (
                len(old) >= 4
                and old[:2] == [2 * a, a]
                and a == b
                and 2 * old[2] > max(z, a + old[3])
            ):
                price = min(price, 2 * k - c - 2)
            loss = 2 * k - price
            if loss <= allowance:
                yield (a, b, z), loss


def flags(m, n):
    def step(S, left, budget, word):
        if budget < 0 or max(S) * 2**left < n:
            return
        if left == 0:
            if n in S and word[-1][2] <= n:
                yield word
            return
        for triplet, charge in transitions(S, budget):
            z = triplet[2]
            yield from step(
                S | {z}, left - 1, budget - charge - int(z > n), word + [triplet]
            )

    return list(step({1}, m, m * m + 2 - n, []))


def center(word):
    assert word[:2] == [(1, 1, 2), (2, 2, 4)]
    degrees = {0, 1, 2, 4}
    zeros = {4}
    products = {(2, 2)}
    for a, b, z in word[2:]:
        ok = a in zeros and b in zeros and z - 1 not in degrees
        if z < a + b:
            ok = ok and (a, b) in products
            for x, y in ((a, b), (b, a)):
                for d in degrees:
                    if d < x and (
                        d + y > z or d + y == z - 1 or d + y == z and d not in zeros
                    ):
                        ok = False
        else:
            products.add((a, b))
        if ok:
            zeros.add(z)
        degrees.add(z)
        zeros -= {j for j in zeros if j - 1 in degrees}
    return zeros


def add(left, right, scale=1):
    return [a + scale * b for a, b in zip(left, right)]


def conv(a, b):
    return [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(33)]


def point_test(word, seed):
    # Direct real integer controls. Track adjoints from the final output:
    # changing a scalar on input X_j changes the output by X_j times
    # the sibling operand times the entire downstream adjoint.
    rng = Random(seed)
    zero = [0] * 33

    def e(j):
        ans = zero.copy()
        ans[j] = 1
        return ans

    reg = {1: e(1)}
    tape = []

    def factor(degree):
        result = reg[degree]
        weights = {degree: 1}
        for i in sorted(reg):
            if i < degree:
                weights[i] = rng.randint(-8, 8)
                result = add(result, reg[i], weights[i])
        return result, weights

    for a, b, z in word:
        assert a + b == z
        x, f = factor(a)
        y, g = factor(b)
        reg[z] = conv(x, y)
        tape.append((a, b, z, x, y, f, g))
    grad = {i: e(0) if i == 32 else [rng.randint(-8, 8)] + [0] * 32 for i in reg}
    cols = list(reg.values()) + [e(0)]
    for a, b, z, x, y, f, g in reversed(tape):
        for top, sibling, weights in ((a, y, f), (b, x, g)):
            v = conv(sibling, grad[z])
            for i, coefficient in weights.items():
                grad[i] = add(grad[i], v, coefficient)
                if i != top:
                    cols.append(conv(v, reg[i]))
    tilt = 8 * reg[4][3] - reg[32][31]
    rank = {}
    p = 1009
    for col in cols:
        v = col[5:33]
        for i in reversed(range(28)):
            if v[i] % p:
                if i in rank:
                    v = [(x - v[i] * y) % p for x, y in zip(v, rank[i])]
                else:
                    rank[i] = [(x * pow(v[i], -1, p)) % p for x in v]
                    break
    return tilt, len(rank)


if __name__ == "__main__":
    for m, n in ((6, 32), (7, 44)):
        words = flags(m, n)
        count = Counter(n in center(word) for word in words)
        print(m, n, count)
        assert count == ({True: 18, False: 3} if n == 32 else {True: 13})
        for w in words:
            if n not in center(w):
                t, rank = point_test(w, 123)
                print(w, "tilt numerator", t, "rank mod 1009", rank)
                if w[3][1] != 2:
                    assert t and rank == 28

print("PASS")
