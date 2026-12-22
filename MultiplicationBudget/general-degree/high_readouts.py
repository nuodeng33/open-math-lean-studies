"""Classify first-order tilted low planes at a general high block.

Upper arguments only use the state-independent prices of BELLMAN §§1-2.
There is no preselection of target histories or terminal head order.
The lower test uses python-flint for independent forward derivatives.
"""

from collections import Counter

from flint import nmod_mat, nmod_poly

import bellman


def candidates(m, n):
    allowance = m * m + 2 - n

    def extend(D, loss, path):
        left = m - len(path)
        if (D[0] << left) < n or loss + sum(u > n for u in D) > allowance:
            return
        if left == 0:
            if n in D and path[-1][2] <= n:
                yield path
            return
        for a, b, z, fee in bellman.children(D, loss, allowance):
            yield from extend(
                tuple(sorted(D + (z,), reverse=True)), fee, path + ((a, b, z),)
            )

    yield from extend((1,), 0, ())


def common_center(path, n):
    # Once the quartic is centered, record degrees for which the next
    # coefficient vanishes on *every* monic vector of that degree.
    if path[:2] != ((1, 1, 2), (2, 2, 4)):
        return False
    D = {0, 1, 2, 4}
    good = {4}
    first = {2: (1, 1), 4: (2, 2)}
    for a, b, z in path[2:]:
        centered = False
        if z == a + b:
            centered = a in good and b in good
            first[z] = (a, b)
        elif first.get(a + b) == (a, b) and a in good and b in good:
            # Compare two actual products with the same leading pair.
            x = max(j for j in D if j < a)
            y = max(j for j in D if j < b)
            centered = (
                x + b <= z
                and a + y <= z
                and (x + b <= z - 2 or (x + b == z and x in good))
                and (a + y <= z - 2 or (a + y == z and y in good))
            )
        if centered and z - 1 not in D:
            good.add(z)
        good.discard(z + 1)
        D.add(z)
    return n in good


def rank_high(path, p=127):
    """Compute the coefficient differential of the direct word at a real point, mod p."""
    X = nmod_poly([0, 1], p)
    reg = {1: X}
    tangent = {1: {}}
    seed = 1

    def draw():
        nonlocal seed
        seed = 48271 * seed % 2147483647
        return seed % p

    def linear(head):
        weights = {head: 1, **{i: draw() for i in sorted(reg) if i < head}}
        value = sum(weights[d] * reg[d] for d in weights)
        deriv = {}
        for d, coefficient in weights.items():
            for j, c in tangent[d].items():
                deriv[j] = deriv.get(j, 0) + coefficient * c
        for d in weights:
            if d < head:
                deriv[len(params)] = reg[d]
                params.append(d)
        return value, deriv

    params = []
    for a, b, z in path:
        assert z == a + b and z not in reg
        A, dA = linear(a)
        B, dB = linear(b)
        reg[z] = A * B
        tangent[z] = {j: dA.get(j, 0) * B + A * dB.get(j, 0) for j in set(dA) | set(dB)}
    jac = [X**0, *reg.values(), *[X * 0 for _ in params]]
    offset = 1 + len(reg)
    for d in reg:
        weight = draw()
        if d == 32:
            assert weight
        for j, c in tangent[d].items():
            jac[offset + j] += weight * c
    M = nmod_mat([[int(col[j]) for col in jac] for j in range(5, 33)], p)
    assert 8 * reg[4][3] != reg[32][31]
    return M.rank()


def main():
    for m, n in [(6, 32), (7, 44)]:
        words = list(candidates(m, n))
        print(
            "degree",
            n,
            "counts by common center",
            sorted(Counter(common_center(w, n) for w in words).items()),
        )
        exceptions = []
        for w in words:
            if not common_center(w, n):
                assert n == 32
                a = w[3][1]
                assert w == (
                    (1, 1, 2),
                    (2, 2, 4),
                    (4, 2, 6),
                    (6, a, 6 + a),
                    (6 + a, 10 - a, 16),
                    (16, 16, 32),
                )
                exceptions.append(a)
                if a == 2:
                    print(w, "square root residue")
                else:
                    rank = rank_high(w)
                    print(w, "high rank mod 127", rank)
                    assert rank == 28
        assert sorted(exceptions) == ([2, 4, 6] if n == 32 else [])
        assert len(words) == (21 if n == 32 else 13)
    print("PASS")


if __name__ == "__main__":
    main()
