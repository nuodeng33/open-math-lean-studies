"""Independent, exact checks for the B residual degree in B-SEVEN.md.

Run with assertions enabled, Python 3.11+ and python-flint 0.9.0.
The supporting inequalities are hints only. Coverage is verified by
checking the boundary of each resulting simplicial chain.
"""

from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path

from flint import fmpz_mat, nmod_poly

NAMES = "uvdwset"
WEIGHTS = (4, 6, 7, 8, 10, 11, 12)
OUTER = [
    (0, 0, 0, 1, 1, 1, 1, 3),
    (0, 0, 0, 2, 1, 2, 3, 6),
    (0, 0, 0, 2, 2, 1, 3, 6),
    (0, 1, 1, 1, 1, 2, 3, 6),
    (0, 1, 1, 1, 2, 1, 3, 6),
    (1, 1, 1, 2, 2, 2, 3, 7),
    (0, 1, 2, 2, 2, 2, 2, 8),
    (1, 1, 1, 2, 2, 2, 4, 8),
    (1, 1, 2, 2, 3, 3, 3, 9),
    (1, 1, 1, 3, 2, 3, 5, 10),
    (1, 1, 1, 3, 3, 2, 5, 10),
    (1, 2, 2, 2, 3, 3, 4, 10),
    (1, 2, 2, 3, 3, 3, 4, 11),
    (0, 1, 2, 3, 4, 2, 6, 12),
    (0, 2, 1, 3, 2, 4, 6, 12),
    (1, 1, 2, 3, 2, 4, 6, 12),
    (1, 2, 1, 3, 4, 2, 6, 12),
    (1, 2, 2, 2, 3, 3, 6, 12),
    (1, 2, 2, 3, 4, 4, 4, 12),
    (1, 2, 3, 3, 4, 4, 4, 13),
    (1, 3, 3, 3, 4, 5, 6, 15),
    (2, 2, 3, 4, 4, 5, 6, 15),
    (2, 3, 2, 4, 5, 4, 6, 15),
    (1, 1, 3, 5, 3, 6, 9, 18),
    (1, 1, 3, 5, 5, 4, 9, 18),
    (1, 3, 1, 5, 4, 5, 9, 18),
    (1, 3, 1, 5, 6, 3, 9, 18),
    (2, 2, 3, 4, 4, 5, 9, 18),
    (2, 3, 2, 4, 5, 4, 9, 18),
    (2, 3, 3, 4, 6, 6, 6, 18),
    (1, 3, 4, 5, 7, 5, 9, 21),
    (2, 4, 5, 6, 6, 7, 8, 23),
    (2, 2, 3, 7, 4, 8, 12, 24),
    (2, 3, 2, 7, 8, 4, 12, 24),
    (2, 3, 6, 4, 6, 8, 6, 24),
    (2, 6, 5, 7, 8, 10, 12, 30),
    (4, 6, 7, 8, 10, 11, 12, 33),
    (4, 6, 9, 8, 12, 13, 12, 39),
]


def weight(m):
    return sum(a * b for a, b in zip(m, WEIGHTS))


def rows(weights=WEIGHTS, cap=33):
    if not weights:
        yield ()
        return
    for i in range(cap // weights[0] + 1):
        for m in rows(weights[1:], cap - i * weights[0]):
            yield (i,) + m


def allowed(m):
    n = 33 - weight(m)
    if n < 0 or n == 1:
        return False
    j = sum(m[:4])
    if sum(m) == 3:
        if j == 1 and n in (2, 3, 5):
            return False
        if j == 2 and n == 5:
            return False
    return True


def masks(pts, outer):
    for ray in outer:
        v = tuple(sum(x * y for x, y in zip(ray, p)) - ray[-1] for p in pts)
        assert max(v) == 0
        yield frozenset(i for i, r in enumerate(v) if r == 0)
    for j in range(7):
        yield frozenset(i for i, p in enumerate(pts) if not p[j])


def volumes(extra=(), outer=OUTER):
    pts = [m for m in rows() if allowed(m) or name(m) in extra]
    assert len(pts) == 269 + len(extra)
    assert pts[0] == (0,) * 7
    allpts = frozenset(range(len(pts)))
    assert all(
        all(not x or m[:j] + (x - 1,) + m[j + 1 :] in pts for j, x in enumerate(m))
        for m in pts
    )
    faces = tuple(masks(pts, outer))

    @lru_cache(None)
    def cone(face, k):
        origin = min(face)
        if k == 0:
            return ((origin,),)
        # Each cut not containing origin drops dimension at least once.
        pieces = {face & h for h in faces if origin not in h}
        return tuple(
            (origin,) + t for cut in pieces if len(cut) >= k for t in cone(cut, k - 1)
        )

    volumes = []
    simplices = 0
    for k in range(8):
        v = 0
        for S in combinations(range(7), k):
            face = allpts
            for j in range(7):
                if j not in S:
                    face = face & faces[-7 + j]
            if not k:
                v += 1
                continue
            boundary = set()
            parts = cone(face, k)
            assert parts and len(parts) == len(set(parts))
            simplices += len(parts)
            for tri in parts:
                assert tri[0] == 0 and len(tri) == k + 1
                m = fmpz_mat([[pts[i][j] for j in S] for i in tri[1:]])
                det = abs(int(m.det()))
                assert det
                v += det
                for edge in combinations(tri, k):
                    simplex = frozenset(edge)
                    boundary.symmetric_difference_update([simplex])
            # A nonzero mod-two chain with no interior boundary covers the slice.
            for edge in boundary:
                assert any(edge <= h and not face <= h for h in faces)
        volumes.append(v)
    mu = sum((-1) ** (7 - i) * v for i, v in enumerate(volumes))
    if extra:
        assert volumes == [1, 27, 334, 2358, 9977, 25055, 34451, 19990] and mu == 2667
    else:
        assert volumes == [1, 27, 331, 2320, 9786, 24584, 33889, 19733] and mu == 2657
    print("normalized volumes", volumes, "Newton number", mu, "simplices", simplices)


def field_witness(degree=2657):
    assert degree in (2657, 2655, 5292)
    dim = 8 if degree == 5292 else 7
    p = 65521
    assert all(p % i for i in range(2, 257))
    data = [
        list(map(int, row.split()))
        for row in Path(__file__)
        .with_name(f"b-gradient-{degree}.txt")
        .read_text()
        .splitlines()
    ]
    assert [len(row) for row in data] == [degree + 1] + [degree] * (dim - 1)
    H = nmod_poly(data[0], p)
    assert H.degree() == degree and H[degree] == 1 and H.gcd(H.derivative()) == 1
    zero = nmod_poly([], p)
    one = nmod_poly([1], p)
    var = [nmod_poly([0, 1], p)] + [nmod_poly(r, p) for r in data[1:]]
    # Lists are now in *descending* X degree. Entries are already in K.
    A, B, k, l, chi, theta = 2, 5, 7, -3, 17, 11
    if degree == 2655:
        chi = A * l + B * k - 2 * k * l
        theta = 2 * A * k * k * l - B * l * l - chi * k * k
    elif degree == 5292:
        theta = var.pop()
    a, b = A + k, B + l
    g = chi + A * l + B * k
    M, N = A + 2 * a, B + 2 * b
    high = 2 * g + 2 * a * b + chi + 2 * a * B + 2 * b * A
    Y = [1, 0, M, N, 2, high] + [i * i % 31 - 7 for i in range(6, 34)]
    Y[-1] = 0
    h = chi - A * l - B * k + 2 * k * l
    assert (h % p == 0) == (degree == 2655)
    T = [one, zero, one * a, one * b, zero, one * g] + [zero] * 7
    T[9] = one * theta
    L = {4: 1, 2: k, 1: l}
    Q = [{i + j: r for i, r in L.items()} for j in [4, 2, 1, 0]] + [
        {i: 1} for i in (2, 1, 0)
    ]
    for z, q in zip(var, Q):
        for i, r in q.items():
            T[12 - i] += z * r

    def divide(V, n):
        # V/T using descending coefficient lists, factoring off the leading powers
        out = []
        for i in range(n + 1):
            out.append(
                (
                    V[i]
                    - sum((u * out[i - j] for j, u in enumerate(T[1 : i + 1], 1)), zero)
                )
                % H
            )
        return out

    C = divide([one * i for i in Y], 29)
    D = divide(C, 25)
    if degree == 2657:
        assert D[9] == 27961
    assert D[9].gcd(H) == one
    assert all(sum((C[21 + i] * r for i, r in q.items()), zero) == 0 for q in Q)
    # Independent monic Euclidean remainder. Use the 21 coefficients of the quotient.
    rem = [one * y for y in Y[:33]]
    for i, y in enumerate(C[:21]):
        for j, z in enumerate(T):
            rem[i + j] = (rem[i + j] - y * z) % H
    assert not any(rem[:21])
    assert not any(rem[32 - i] for i in (11, 10, 9, 7))
    assert all(rem[32 - i] == r * rem[24] for i, r in [(6, A), (5, B), (3, chi)])
    # Hessian -res Y Q_i Q_j / T^2 over the finite etale algebra.
    cols = Q + ([{3: 1}] if dim == 8 else [])
    J = [
        [
            -sum(
                (
                    D[9 + i + j] * (a1 * b1)
                    for i, a1 in q.items()
                    for j, b1 in r.items()
                ),
                zero,
            )
            for r in cols
        ]
        for q in Q
    ]
    if dim == 8:
        theta0 = 2 * A * k * k * l - B * l * l - chi * k * k

        def quotient(y):
            return h * (y[13] + k * y[11] + l * y[10]) + (theta - theta0) * y[9]

        assert not quotient(D) % H
        F = divide(D, 9)

        def delta_m(q):
            return [
                -2
                * sum(
                    (r * F[n - 12 + i] for i, r in q.items() if n - 12 + i >= 0), zero
                )
                for n in range(14)
            ]

        J.append([quotient(delta_m(q)) % H for q in cols])
        J[7][7] += D[9]
    for i in range(dim):
        g, inv, _ = J[i][i].xgcd(H)
        assert g == one
        for a1 in range(i + 1, dim):
            r = (J[a1][i] * inv) % H
            for j in range(i, dim):
                J[a1][j] = (J[a1][j] - r * J[i][j]) % H
            assert not J[a1][i]
    print(
        "prime",
        p,
        "squarefree degree",
        H.degree(),
        "residues, remainder and Hessian PASS"
        if dim == 7
        else "residues, remainder, quotient row and Jacobian PASS",
    )


def unit7(i):
    return tuple(int(i == j) for j in range(7))


def dot(p, q):
    return sum(a * b for a, b in zip(p, q))


def normals(row):
    # Polar region in nonnegative growth rates. Work in homogeneous coordinates.
    sizes = tuple(max(m[i] for m in row if m[i] == sum(m)) for i in range(7))
    d = lcm(*sizes)
    pts = {}
    for b in product((0, 1), repeat=7):
        ray = tuple(d * e // s for e, s in zip(b, sizes)) + (d,)
        pts[ray] = frozenset((j, e) for j, e in enumerate(b))
    for m in sorted(row, key=sum, reverse=True):
        f = {r: dot(m, r) - r[7] for r in pts}
        if max(f.values()) <= 0:
            continue
        new = {r: I if f[r] < 0 else I | {m} for r, I in pts.items() if f[r] <= 0}
        for r, I in pts.items():
            if f[r] <= 0:
                continue
            for q, K in pts.items():
                if f[q] >= 0:
                    continue
                common = I & K
                if len(common) < 6:
                    continue
                # Endpoints of a cut edge are the only vertices on it.
                if any(common <= T for y, T in pts.items() if y != q and y != r):
                    continue
                a = tuple(f[r] * y - f[q] * x for x, y in zip(r, q))
                z = gcd(*a)
                a = tuple(t // z for t in a)
                new[a] = common | {m}
        pts = new
    return tuple(pts)


def d_rows():
    E = [m for m in rows() if allowed(m)]
    return [
        tuple(tuple(x - a for x, a in zip(m, unit7(i))) for m in E if m[i])
        for i in range(7)
    ]


def name(p):
    return "".join(a * x for a, x in zip(NAMES, p)) or "1"


def clip(C, a):
    # Clipped hull represented by old vertices on this side and all crossing segment cuts.
    pos = [r for r in C if dot(a, r) > 0]
    neg = [r for r in C if dot(a, r) < 0]
    out = {r for r in C if dot(a, r) == 0}
    for r in pos:
        for q in neg:
            t = tuple(dot(a, r) * b - dot(a, q) * c for b, c in zip(q, r))
            g = gcd(*t)
            out.add(tuple(u // g for u in t))
    return tuple(out | set(pos))


def trace(P, C, high, used=frozenset()):
    if not C:
        return True
    choices = []
    for j, row in enumerate(P):
        if j in used:
            continue
        dom = [
            {p for p in row if dot(p, r) == v}
            for r, v in [(r, max(dot(q, r) for q in row)) for r in C]
        ]
        for p in set.intersection(*dom):
            if not high(j, p):
                continue
            cuts = {
                tuple(r for r, d in zip(C, dom) if q in d)
                for q in set.union(*dom)
                if q != p
            }
            if C in cuts:
                continue
            cuts = {cut for cut in cuts if not any(set(cut) < set(c) for c in cuts)}
            choices.append((max(map(len, cuts), default=0), j, p, tuple(sorted(cuts))))
            if not cuts:
                return True
    if not choices:
        return False
    _, j, _, cuts = min(choices)
    return all(trace(P, cut, high, used | {j}) for cut in cuts)


def fixed(j, p):
    a = weight(p) + WEIGHTS[j]
    return (
        a >= 30
        or a == 28
        or (a in (26, 27, 29) and sum(p) == 2)
        or (j == 6 and name(p) == "t")
    )


def remainder_rates(P, tag, C):
    # Each remaining cell must lie in the single box of B-SEVEN, or
    # admit a unique leading term. The three edge cases are verified here.
    if tag == "u:vdt":
        assert all(r[1] == r[2] and r[6] >= 2 * r[1] for r in C)
        # d_w has vdt at the top. A tie is possible only at the t axis or t=2v.
        for r in C:
            best = r[1] + r[2] + r[6]
            assert max(dot(q, r) for q in P[3]) == best
            if r[1] == 0:
                assert sum(r[:6]) == 0
                assert all(dot(q, r) < r[6] for q in P[6] if name(q) != "t")
            for q in P[3]:
                if dot(q, r) == best and name(q) != "vdt":
                    if name(q) == "vvvd":
                        assert r[6] == 2 * r[1]
                    else:
                        assert r[1] == 0
        C = tuple(r for r in C if r[6] == 2 * r[1])
    if tag == "e:vvv":
        # d_t has v^3 at the top, uniquely unless v and d have the same rate.
        for r in C:
            assert r[2] <= r[1]
            assert max(dot(q, r) for q in P[6]) == 3 * r[1]
            if r[2] < r[1]:
                assert [name(q) for q in P[6] if dot(q, r) == 3 * r[1]] == ["vvv"]
        C = tuple(r for r in C if r[1] == r[2])
    for r in C:
        assert (
            r[0] == 0
            and r[1] == r[2] > 0
            and max(r[3], r[4]) <= r[1]
            and 2 * r[5] <= 3 * r[1]
            and r[6] <= 2 * r[1]
        )
    assert C


def verify_rates():
    P = d_rows()
    cases = set()
    hits = 0
    for i, row in enumerate(P):
        R = normals(row)
        for p in row:
            if fixed(i, p):
                continue
            C = tuple(r for r in R if dot(r, p) == r[-1])
            if not C:
                continue
            hits += 1
            if trace(P, C, fixed):
                continue
            for sep in [(0, 0, 0, 0, 1, -1, 0), (0, 0, 3, 0, 0, 0, -1)]:
                if all(
                    trace(P, clip(C, tuple(s * x for x in sep)), fixed) for s in (-1, 1)
                ):
                    break
            else:
                tag = NAMES[i] + ":" + name(p)
                cases.add(tag)
                remainder_rates(P, tag, C)
    assert cases == {"u:vdt", "u:vvvd", "s:vvd", "e:vvv"}
    v = {name(m) for m in rows() if allowed(m) and dot(m, (0, 2, 2, 2, 2, 3, 4)) >= 10}
    assert v == {"dddt", "vdwt", "vvdt", "vvvt", "vvddd", "vvvdw", "vvvvd", "vvvvv"}
    print("low terms on outer faces", hits, "remaining leading cases", sorted(cases))


if __name__ == "__main__":
    volumes()
    field_witness()
    verify_rates()
