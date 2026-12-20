"""Exact resultant checks for PHYSICAL.md. Requires python-flint and fourteen.py."""

from functools import reduce
from itertools import combinations, pairwise

from flint import fmpq_mpoly_ctx
from fourteen import equations

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

V = fmpq_mpoly_ctx.get(
    (
        "eps",
        "U",
        "W",
        "L",
        "G",
        "b",
        "a",
        *[f"S{i}" for i in range(15)],
        *[f"B{i}" for i in range(3, 16)],
        "delta",
        "dummy",
        "p",
        "q",
        "rho",
        "J",
    )
)
v = V.gens()
eps, U, W, L, G, B, A = v[:7]
r, delta, _, p, q, rho, J = v[34:]
o = V.constant(1)
zz = V.constant(0)


def sub(poly, changes):
    args = list(v)
    for i, val in changes.items():
        args[i] = val
    return poly.compose(*args)


def generate():
    rows, _ = equations()
    for row, d in zip(rows, (2, 3, 3, 3, 5, 5, 5, 5), strict=True):
        out = {}
        for m, co in row.to_dict().items():
            h = d - 2 * m[0] - m[1] - m[2] - m[3] - 2 * m[4] - sum(m[22:35])
            assert h >= 0
            key = (h, *m[1:35], m[0], 0, 0, 0, 0, 0)
            assert key not in out
            out[key] = co
        yield V.from_dict(out)


E = list(generate())


def gcd(seq):
    return reduce(lambda f, g: f.gcd(g), seq, zz)


def det(mat):
    if len(mat) == 1:
        return mat[0][0]
    return sum(
        (
            (-1) ** i * v * det([r[:i] + r[i + 1 :] for r in mat[1:]])
            for i, v in enumerate(mat[0])
            if v
        ),
        zz,
    )


def make(side, d=1):
    rows = [
        sub(
            sub(P, {5 + side: o, 35: d * o, **{j: zz for j in range(22, 35)}}),
            {
                6 - side: (v[21 - side] - v[37 + side]) / 4,
                18: J + 3 * v[20] * v[21] / 4,
            },
        )
        for P in E
    ]
    small = [0, 1, 37, 40] if not side else [2, 38, 40, (0, 20)]
    main = 2 - side
    vals = []
    for ri, P in enumerate(rows):
        if ri == main:
            continue
        row = []
        for i in small:
            F = (
                P.derivative(i)
                if isinstance(i, int)
                else P.derivative(i[0]).derivative(i[1])
            )
            row.append(sub(F, {j: zz for j in range(41) if j not in [3, 4, main]}))
        assert all(z.degrees()[main] <= 3 for z in row)
        vals.append(row)
    return vals


def mats(side, d=1):
    main = 2 - side
    m = 2 * G - 2 * L**2 - d
    f = 4 * L**3 + 3 * d * L
    return [
        [
            sum(
                (
                    c * m ** (3 - a[main]) * f ** a[main] * L ** a[3] * G ** a[4]
                    for a, c in A.to_dict().items()
                ),
                zz,
            )
            for A in row
        ]
        for row in make(side, d)
    ]


def poleres(side):
    M = mats(side)
    polys = {ind: det([M[i] for i in ind]) for ind in combinations(range(7), 4)}
    polys = {k: sub(P, {4: (G + 2 * L * L + 1) / 2}) for k, P in polys.items() if P}
    g = gcd(polys.values())
    return g, {k: P // g for k, P in polys.items()}


def ginf(side, d):
    main = 2 - side
    rows = [
        sub(
            sub(P, {5 + side: o, 35: d * o, **{j: zz for j in range(22, 35)}}),
            {
                6 - side: (v[21 - side] - v[37 + side]) / 4,
                18: J + 3 * v[20] * v[21] / 4,
            },
        )
        for P in E + [G * E[3] + 2 * E[4] + E[5]]
    ]
    f = 2 * L**3 + 3 * d * L / 2
    small = [0, 1, 37, 40] if not side else [2, 38, 40, (0, 20)]
    vals = []
    for ri, P in enumerate(rows):
        if ri == main or ri in [4, 6, 7]:
            continue
        row = []
        k = int(ri >= 3)
        for i in small:
            F = (
                P.derivative(i)
                if isinstance(i, int)
                else P.derivative(i[0]).derivative(i[1])
            )
            A = sub(F, {j: zz for j in range(41) if j not in [3, 4, main]})
            row.append(
                sum(
                    (
                        c * f ** a[main] * L ** a[3]
                        for a, c in A.to_dict().items()
                        if a[4] == a[main] + k + int(i == 1 + side)
                    ),
                    zz,
                )
            )
        vals.append(row)
    return vals


def unit(side):
    return [
        sub(
            P,
            {
                5 + side: o,
                0: o,
                **{j: zz for j in range(7, 35) if j != 20},
                **({6: zz, 20: zz} if side == 0 else {}),
            },
        )
        for P in E
    ]


def ulin():
    R = unit(0)
    R = [sub(f, {3: U * W / 2}) for f in R]
    assert R[3].derivative(4) == 4
    return [sub(f, {4: -R[3].subs({4: 0}) / 4}) for f in R]


def uquad():
    R = unit(1)
    A = R[1].subs({2: 0, 5: 0, 20: 0})
    mat = [[P.derivative(i).subs({2: 0, 5: 0, 20: 0}) for i in (2, 5, 20)] for P in R]
    return A, mat


def getmins():
    A, m = uquad()
    idx = list(combinations([0, 2, 3, 4, 5, 6], 3))
    mins = [det([m[j] for j in k]) for k in idx]
    r = [A.resultant(k, 4) for k in mins]
    return idx, mins, r


def leading(P, k):
    assert all(m[4] - m[1] - m[2] <= k for m in P.monoms())
    return V.from_dict(
        {
            (*m[:4], 0, *m[5:]): c
            for m, c in P.to_dict().items()
            if m[4] - m[1] - m[2] == k
        }
    )


def leading_set(Y):
    C = G * Y[3] + 2 * Y[4] + Y[5]
    return [
        leading(P, k)
        for P, k in zip([Y[0], Y[1], Y[2], Y[3], Y[5], C], [0, 0, 0, 1, 1, 1])
    ]


def largeunit():
    Y = [sub(P, {0: o, 6: o, **{j: zz for j in range(7, 35) if j != 20}}) for P in E]
    R = leading_set(Y)
    return [sub(t, {1: -R[1].subs({1: 0}) / 2, 2: -R[2].subs({2: 0}) / 2}) for t in R]


def check_support():
    # At infinity in G replace U,W by U/G,W/G before taking the leading part.
    c = G * E[3] + 2 * E[4] + E[5]
    assert c.degrees()[4] <= 1
    small = leading_set(E)
    assert all(E[i].derivative(4) == 2 * v[i] for i in (1, 2))
    for rows, indices in ((E, list(range(8))), (small, [0, 1, 2, 3, 5, 8])):
        for j, f in zip(indices, rows, strict=True):
            if j != 1:
                for m in f.monoms():
                    # In the quadratic unit case every term needs an odd input.
                    assert (
                        m[2]
                        or m[5]
                        or any(m[i] for i in range(8, 22, 2))
                        or any(m[22:35])
                    )
    for side in (0, 1):
        for j, f in enumerate(E + [c]):
            if j == 2 - side:
                continue
            f = sub(
                sub(f, {5 + side: o, **{i: zz for i in range(22, 35)}}),
                {
                    6 - side: (v[21 - side] - v[37 + side]) / 4,
                    18: J + 3 * v[20] * v[21] / 4,
                },
            )
            for m in f.monoms():
                if not side:
                    assert m[0] + m[1] + m[37] + m[40]
                elif not (m[2] + m[38] + m[40]):
                    assert m[0] and sum((23 - i) * m[i] for i in range(7, 22)) >= 3
    print("Full row supports and large-G bounds passed.")


def check_poles():
    rows = [
        sub(t, {0: zz, 35: o, 5: o, 6: o, **{j: zz for j in range(7, 35)}}) for t in E
    ]
    rows = [sub(t, {2: U}) for t in rows]
    assert gcd(rows[0].resultant(rows[1].resultant(k, 4), 1) for k in rows[3:]) == 1
    for side in (0, 1):
        mat = make(side)
        mat = [[sub(z, {3: zz, 4: o / 2}) for z in row] for row in mat]
        assert gcd(det(g) for g in combinations(mat, 4)) == v[2 - side]
        g, M = poleres(side)
        assert 4 * g == L * (4 * L**2 + 3) * G**6
        polys = list(M.values())
        assert gcd(polys[0].resultant(y, 3) for y in polys[1:]) == G**90
        big = ginf(side, 1)
        assert 4 * gcd(det(m0) for m0 in combinations(big, 4)) == L * (4 * L**2 + 3)
        print("Pole side", side, "minor and resultant gcds passed.")


def check_unit():
    R = ulin()
    assert not R[0] and not R[3]
    pairs = [(1, j) for j in (2, 4, 5, 6, 7)] + [(2, j) for j in (4, 5, 6, 7)]
    Z = [R[i].resultant(R[j], 35) for i, j in pairs]
    assert gcd(Z[0].resultant(t, 2) for t in Z[1:]) == (U + 1) ** 7
    assert R[1].subs({1: -1}) == delta / 2
    R = [sub(t, {1: zz, 5: zz, 20: zz}) for t in unit(1)]
    assert R[3] == W * (12 * L**2 - 20 * L + 3 * delta + 6)
    assert R[2] == W * (2 * G - 2 * L**2 + 6 * L - delta - 2)
    R = [
        sub(
            sub(z, {4: L**2 - 3 * L + delta / 2 + 1}),
            {35: (-12 * L**2 + 20 * L - 6) / 3},
        )
        for z in R
    ]
    assert R[1] == W**2 + 8 * L**3 - 20 * L**2 + 50 * L / 3 - 4
    assert gcd(R[1].resultant(t, 2) for t in R[4:]) == (R[1] - W**2) / 8
    print("Unit: linear and nonzero W branches passed.")
    assert leading_set(unit(0))[3] == 4
    R = largeunit()
    assert R[3].subs({20: 0}) == 4 * B * (6 * L + B**2 - 5)
    assert all(not (t.subs({20: 0}) % B) for t in R)
    F = [sub(z.subs({20: 0}) // B, {3: (5 - B**2) / 6}) for z in R]
    assert gcd(F[0].resultant(z, 35) for z in F[4:]) == 1
    mat = [[z.derivative(j).subs({20: 0, 5: 0}) for j in (5, 20)] for z in R if z]
    polys = [det(k) for k in combinations(mat, 2)]
    assert gcd(polys[0].resultant(y, 35) for y in polys[1:]) == 1
    print("Unit: G infinite passed.")


def check_rank():
    A0, _ = uquad()
    _, M, R = getmins()
    # U=0.
    f = A0.subs({1: 0})
    Z = [f.resultant(k.subs({1: 0}), 35) for k in M]
    assert (
        72 * gcd(Z[0].resultant(t, 4) for t in Z[1:]) == (2 * L - 1) * (6 * L - 5) ** 2
    )
    assert sub(f, {3: o / 2}) == delta and sub(f, {3: 5 * o / 6}) == 17 * o / 27
    # U=1-2L.
    X = [sub(z, {1: o - 2 * L}) for z in R]
    assert gcd(X) == delta
    X = [x // delta for x in X]
    assert (
        16 * gcd(X[0].resultant(y, 35) for y in X[1:])
        == (L - 1) ** 4 * (2 * L - 1) ** 4
    )
    assert gcd(sub(z, {1: -o, 3: o}) for z in R) == delta**2
    # Generic U. All candidates of L=1 and L=1/2 also tested.
    Z = [R[0].resultant(y, 35) for y in R[1:]]
    assert gcd(sub(z, {3: o / 2}) for z in Z) == U**9
    assert gcd(sub(z, {3: o}) for z in Z) == U**7 * (U + 1) ** 9
    F = U**7 * (U + 2 * L - 1)
    assert gcd(Z) == F
    Z = [z // F for z in Z]
    H = Z[0].gcd(Z[1])
    assert not (Z[2] % H)
    p0 = 144 * L**6 - 480 * L**5 + 748 * L**4 - 680 * L**3 + 361 * L**2 - 100 * L + 11
    assert (
        288 * gcd(H.resultant(Z[j], 1) for j in (3, 4, 6))
        == (2 * L - 1) * p0 * (L - 1) ** 30
    )
    # Sturm sequence at +/- infinity.
    seq = [p0, p0.derivative(3)]
    while True:
        z = -(seq[-2] % seq[-1])
        if not z:
            break
        seq.append(z)

    def variation(side):
        signs = [int(z.leading_coefficient() > 0) * 2 - 1 for z in seq]
        signs = [
            sgn * side ** int(z.degrees()[3]) for sgn, z in zip(signs, seq, strict=True)
        ]
        return sum(i != j for i, j in pairwise(signs))

    assert variation(1) == variation(-1)
    print("Unit: exceptional loci and the sextic passed.", flush=True)
    A1, B1, C1 = [z // H for z in Z[:3]]
    assert A1.resultant(B1, 1).gcd(A1.resultant(C1, 1)) == (L - 1) ** 64
    print("Unit: last two resultants have gcd (L-1)^64.")


if __name__ == "__main__":
    check_support()
    check_poles()
    check_unit()
    check_rank()
