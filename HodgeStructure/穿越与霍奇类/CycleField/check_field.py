"""Integer signatures for order 163. No dependencies or floating-point steps."""

from collections import Counter

ell, P, T = 163, 81, -3


def atom(j, a=1):
    return [a if i == j % P else 0 for i in range(P)]


def add(a, b, m=1):
    return [x+m*y for x, y in zip(a, b)]


def reverse(a):
    return [a[-i] for i in range(P)]


def product(a, b):
    return [sum(a[i]*b[(j-i) % P] for i in range(P)) for j in range(P)]


def table(sign, common):
    f = add(add(atom(0, -2), atom(1)), atom(-1))
    v = add(atom(0, 9), add(atom(2), atom(-2, -1)), 3*sign)
    z = [add(f, v, 30), v, add([-x for x in f], v, -31)]
    assert sum(abs(x) for row in (v, z[0]) for x in row) == 465
    return [product(common, row) for row in z]


def signatures(rows):
    weights = []
    for row in rows:
        assert sum(c*pow(T, j, ell) for j, c in enumerate(row)) % ell == 0
        w = []
        for a in range(P):
            z = sum(c*(ell-2*pow(T, a+j, ell)) for j, c in enumerate(row))
            assert z % ell == 0
            w.append(z//ell)
        weights.append(w)
    return list(zip(*weights))


def count_cells(triples):
    test = (3, 86, 89)
    return [sum(tuple(sorted(map(abs, t))) == test for t in triples[j::9])
            for j in range(9)]


def main():
    assert pow(T, P, ell) == 1 and pow(T, P//3, ell) != 1
    assert pow(T, 77, ell) == ell-2
    common = add(atom(0, 2), atom(77))
    pos, neg = [table(sign, common) for sign in (1, -1)]
    for rows in (pos, neg):
        lengths = [sum(map(abs, row)) for row in rows]
        assert lengths == [1170, 39, 1209]
        assert [(2424-2*l)//2 for l in lengths] == [42, 1173, 3]
    a, b = map(signatures, (pos, neg))
    assert Counter(a) == Counter(b)
    assert len(Counter(a)) == 18 and max(max(map(abs, t)) for t in a) == 465
    ca, cb = count_cells(a), count_cells(b)
    assert ca == [0, 3, 0, 0, 1, 0, 1, 2, 1]
    assert cb == [0, 1, 1, 0, 1, 2, 1, 1, 1]
    assert max(ca) != max(cb)
    for side in (a, b):
        assert [max(map(abs, col)) for col in zip(*side)] == [450, 15, 465]

    # Every coefficient-field real embedding of a possible comparison
    # determines a simultaneous absolute-signature match after translation.
    def double_counts(side, shift):
        return Counter((abs(side[j][i]), abs(side[(j+shift) % P][i]))
                       for i in range(3) for j in range(P))

    shifts = [j for j in range(P) if double_counts(a, j) == double_counts(b, j)]
    assert shifts == [0, 4, 77]
    print("Compatible two-place shifts:", shifts)
    print("Signed triples match:", len(a), "words over", len(Counter(a)), "types.")
    print("Cell counts:", ca, cb)
    print("Genus and lengths:", 81*2422, tuple(m*2422 for m in (6, 27, 465)))

    # A second table. Here inversion of the whole period matches every
    # oriented signature and all 243 individual unsigned values are distinct.
    C = [ell-2*pow(T, j, ell) for j in range(P)]
    V = add(atom(0), atom(1, 2))
    pos = table(1, product(C, reverse(V)))
    neg = table(-1, product(C, V))
    a, b = map(signatures, (pos, neg))
    assert all(a[i] == b[-i] for i in range(P))
    absolute = {abs(x) for t in a for x in t}
    assert len(absolute) == 243 and min(absolute) == 3
    print("Distinct matched absolute signatures:", len(absolute))
    print("Input norms:", [sum(map(abs, row)) for row in pos+neg])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
