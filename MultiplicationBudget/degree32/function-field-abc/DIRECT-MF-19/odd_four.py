"""Add S1 to the three secondary odd columns of odd_surface."""

from fractions import Fraction

import odd_surface as core
from odd_surface import ctx, det, prep, quotient, sign, splitm, x, y, z
from odd_weights import principal

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def fourth_column():
    # Extract the part linear in S1 at p=1. No G occurs in this column.
    rows = list(principal())[5][0]
    out = []
    for i, j in enumerate((0, 2, 3, 4, 5, 6)):
        coeff = ctx.constant(0)
        for m, c in rows[j].subs({2: 0, 5: 0, 6: 0}).terms():
            a, b, w, h, g, q, v = map(int, m)
            assert w == g == q == v == 0
            xp = a + b + h - (2, 3, 3, 5, 5, 5)[i]
            zp = b + (0, 1, 1, 2, 2, 2)[i]
            assert xp >= 0
            scale = Fraction(2) ** (
                (28, 43, 42, 72, 71, 73)[i] - 18 - 8 * a - 12 * (b + h)
            )
            term = Fraction(str(c)) * scale
            assert term.denominator == 1
            coeff += term.numerator * x**xp * y**h * z**zp
        out.append(coeff)
    assert out == [
        0,
        -2 * z,
        -z,
        0,
        (128 * y - 192) * z**3,
        (384 * y - 512 * z - 256) * z**3,
    ]
    return out


def cap(cols, kind):
    # Positive multiples of (V,|Z|,|R|,|S|,|T|), or their negatives.
    v, u, r, s, t = cols
    unit = 10**5

    def upper(a, b):
        assert (a.nrows(), a.ncols()) == (b.nrows(), b.ncols())
        return max(
            0,
            max(
                -((-unit * int(i)) // int(j)) for i, j in zip(a.entries(), b.entries())
            ),
        )

    if kind == -2 and sign(s):
        return upper(r, s) * upper(t, s) < 16 * unit**2
    if kind == 2 and sign(r) and sign(t):
        return 16 * upper(s, r) * upper(s, t) < unit**2
    if kind == -1 and sign(u):
        h = upper(v, u)
        return (
            h * upper(r, u) < unit**2
            and h**3 * upper(s, u) < unit**4
            and h**5 * upper(t, u) < unit**6
        )
    if kind == 1 and sign(v):
        h = upper(u, v)
        return any(
            sign(p) and h ** (k - 1) * upper(u, p) < unit**k
            for k, p in ((2, r), (4, s), (6, t))
        )
    return False


def face(axis, side, box, d, sg, kind):
    fs = [
        (-1) ** j
        * quotient(det(tuple(range(6)), tuple(k for k in range(7) if k != j)), z**3)
        * sg[j - 2]
        for j in range(2, 7)
    ]
    common = tuple(max(int(p.degrees()[j]) for p in fs) for j in range(3))

    def init(key):
        # key=k for a maximal minor, or (i,j,k) for a five-row minor.
        if isinstance(key, int):
            return prep(fs[key], axis, side, box, d, common if kind else None)
        i, j, k = key
        rows = tuple(h for h in range(6) if h != i)
        cols = tuple(h for h in range(7) if h not in (j + 2, k + 2))
        f = (-1) ** (k - int(j < k)) * sg[k] * det(rows, cols)
        deg = (10, 32, 38) if kind == 2 else None
        if deg:
            assert all(a <= b for a, b in zip(f.degrees(), deg))
        return prep(f, axis, side, box, d, deg)

    def rec(source, depth):
        tab = {}

        def get(key):
            if key not in tab:
                tab[key] = source(key)
            return tab[key]

        def checked(keys, mode):
            signs = set()
            for key in keys:
                if key is None:
                    continue
                u = sign(get(key))
                if u and -u in signs:
                    return True
                if u:
                    signs.add(u)
            if mode:
                zero = get(next(key for key in keys if key is not None)) * 0
                if cap([get(key) if key is not None else zero for key in keys], mode):
                    return True
            return False

        if checked(range(5), kind):
            return 1

        # Use ONE five-row matrix for all five rays on this entire rectangle.
        if depth >= 11 and not any(sign(get(k)) for k in range(5)):

            def ray(i, j):
                keys = [(i, j, k) if k != j else None for k in range(5)]
                return checked(keys, 2 if kind == 2 and j not in (2, 4) else 0)

            if any(all(ray(i, j) for j in range(5)) for i in (5, 3, 4, 2, 1, 0)):
                return 1

        assert depth < 45, (axis, side, box)

        def sub(half):
            def shifted(key):
                a = get(key)
                if depth % 2 == 0:
                    return splitm(a.nrows() - 1, half) * a
                return a * splitm(a.ncols() - 1, half).transpose()

            return rec(shifted, depth + 1)

        return sub(0) + sub(1)

    return rec(init, 0)


# Coordinates have denominator 1000 except H, which has denominator 10000.
A = [(3000, 13000), (1030, 1050), (240, 270)]
B = [(700, 13000), (940, 1080), (190, 290)]
C = [(350, 13000), (940, 1110), (190, 340)]
D = [(185, 720), (310, 755), (60, 170)]
E = [(25, 4100), (770, 826), (410, 690)]
F = [(25, 4100), (776, 826), (450, 690)]
G = [(25, 4100), (784, 826), (425, 450)]
STEP = [(25, 4100), (776, 784), (450, 450)]
H = [(85, 3600), (5400, 8580), (870, 1670)]


def check(box, code, point, kind=0, pivot=(0, 1, 2)):
    sg = (1,) + tuple(1 if c == "+" else -1 for c in code)
    d = 10000 if box is H else 1000
    if box is F:
        assert F[0] == G[0] == STEP[0] and F[1][1] == G[1][1]
        assert STEP[1] == (F[1][0], G[1][0])
        assert STEP[2] == (F[2][0], G[2][1]) and F[2][0] == G[2][1]
        faces = [(a, b, h) for h in (F, G) for a in (0, 1) for b in (0, 1)]
        faces.extend([(2, 0, G), (2, 1, F), (2, 0, STEP)])
    else:
        faces = [(a, b, box) for a in range(3) for b in range(2)]
    counts = [face(a, b, h, d, sg, kind) for a, b, h in faces]
    print("Boundary", code, kind, counts, flush=True)
    idx = 3 if box is core.bzs else 6
    radius = (1000000, 1000, 10000) if idx == 3 else (100000,) * 3
    small = [(p - r, p + r) for p, r in zip(point, radius)]
    assert core.inside(box, small, d)
    assert core.center(small, pivot, sg[idx - 2], idx=idx)
    core.interior(box, small, d, 10**8, (0, 1, 2, idx))
    if idx == 3:
        core.interior(box, [], d, 10**8, (0, 1, 3, 6))
    if box is F:
        core.interior(G, [], d, 10**8, (0, 1, 2, 6))


def quadratic(p):
    # X_old = X + 4*(Y-17/20)^2. Clear 100^4 on all entries.
    value = ctx.constant(0)
    for (i, j, k), c in p.terms():
        assert i <= 4
        value += c * (100 * x + (20 * y - 17) ** 2) ** i * y**j * z**k * 100 ** (4 - i)
    return value


def verify():
    original = core.M
    mat = [row + [t] for row, t in zip(original, fourth_column())]
    try:
        core.M = mat
        det.cache_clear()
        alpha = (704660699, 104743287, 26545097)
        beta = (41301579, 55888550, 10285571)
        gamma = (381404637, 81043429, 67141430)
        check(A, "----", alpha)
        check(B, "--+-", alpha)
        check(core.bp, "++--", (787647, 86056253, 16459714))
        check(C, "-++-", alpha, -1)
        check(core.bn, "---+", beta, pivot=(0, 1, 3))
        check(D, "--++", beta, -2, (0, 1, 3))
        core.shear()
        check(core.bzs, "+++-", (2791481183, 84078831, 2310273), 1)

        core.M = [[p.compose(x, y + z, z) for p in row] for row in mat]
        det.cache_clear()
        check(E, "++++", gamma)
        check(F, "+-++", gamma, 2)

        core.M = [[quadratic(p) for p in row] for row in mat]
        det.cache_clear()
        check(H, "++-+", (7402518, 55888550, 10285571))
    finally:
        core.M = original
        det.cache_clear()


if __name__ == "__main__":
    verify()
