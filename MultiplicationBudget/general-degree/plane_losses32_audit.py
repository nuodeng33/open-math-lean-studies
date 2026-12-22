"""Independent regularity, degree and sign checks for two degree-32 papers.
Run python -B plane_losses32_audit.py inside a checkout with the pinned graph.
In a separate directory use --repo and --data. Requires python-flint and SymPy.
"""

import argparse
import json
import subprocess
import sys
from itertools import combinations, pairwise
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpq as Q
from flint import fmpq_mat as Matrix
from flint import fmpq_mpoly_ctx as Ring
from flint import fmpq_poly as Poly

PIN = "ebd7f53001554bc0566b20fc881f3adabeaf2797"
HERE = Path(__file__).resolve().parent
S = Ring.get(["a", "l"] + [f"c{i}" for i in range(2, 14)])
T = Ring.get(["z", "u", "v"])
a, l, *c0 = S.gens()
c = [S.constant(1), S.constant(0), *c0]
z, u, v = T.gens()


def polys(repo):
    # Read only the original endpoint. Do not call any of the three
    # vertical/plane/loss verifiers, or their chart or resultant helpers.
    sources = [
        "a_exchange/boundary_chart/" + f + ".py" for f in ("model", "polynomial")
    ]
    sources.extend(
        "synthesis/a_" + f + ".py"
        for f in ("shift_high", "joint_certificate", "linear_head", "linear_endpoint")
    )
    with TemporaryDirectory(dir=HERE, prefix="graph-audit-") as tmp:
        dest = Path(tmp)
        for name in sources:
            f = dest / name
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_bytes(
                subprocess.check_output(
                    [
                        "git",
                        "cat-file",
                        "blob",
                        PIN + ":MultiplicationBudget/degree32/" + name,
                    ],
                    cwd=repo,
                )
            )
        save = sys.path.copy()
        try:
            sys.path.insert(0, str(dest / "synthesis"))
            import a_linear_endpoint as source

            assert Path(source.__file__).resolve().parent == dest / "synthesis"
            rows = source.endpoint(with_k=True)
        finally:
            sys.path[:] = save
    P, qp, D, B, other = [p.subs({34: 0}) for p in rows]
    assert all(
        all((i in (3, 6, *range(10, 22))) or h <= 0 for i, h in enumerate(p.degrees()))
        for p in [P, qp, D, B]
    )
    # Map the raw variables directly into Q[a,l,c2,...,c13]. Then apply the
    # constant pivots to one equation at a time in the target coordinates.
    vals = [S.constant(0) for _ in source.ctx.gens()]
    vals[3] = l
    for j in range(2, 14):
        vals[23 - j] = sum(c[i] * c[j - i] for i in range(j + 1))
    vals[6] = a + vals[21] / 4
    assert (
        other - B
        == 2 * source.l * D
        + (
            -4 * source.l * source.ctx.gen(6)
            + 2 * source.l * source.S[14]
            + source.S[13]
        )
        * P
    )
    shifts = []
    for p, j, co in [(P, 13, -2), (D, 11, 2), (B, 10, 2)]:
        assert p.derivative(j) == co and all(p.degrees()[i] <= 0 for i in range(7, j))
        delta = -p.compose(*vals) / co
        shifts.append(delta)
        vals[j] += delta
        assert not p.compose(*vals)
    assert not any(p.compose(*vals) for p in (P, D, B))
    # No low slot has entered, and S5 is available for the real sign test.
    assert qp.compose(*vals).derivative(11) == 2
    F, G, J = shifts
    G -= vals[21] * F / 2
    J -= vals[20] * F / 2
    for p, degree in zip((F, G, J), (10, 12, 13), strict=True):
        assert {
            sum(i * j for i, j in zip(m, (2, 1, *range(2, 14)), strict=True))
            for m in p.monoms()
        } == {degree}
    print("Derived F,G,J at weights 10,12,13 from the original endpoint")
    return F, G, J


def quarter(raw):
    # If C=A^(1/4) then 4 A C' = A' C. Each raw[k] is [x^k]A.
    out = [raw[0]]
    for m in range(1, 14):
        out.append(
            sum((5 * k - 4 * m) * raw[k] * out[m - k] for k in range(1, m + 1))
            / (4 * m)
        )
    return out


def angular(polys, i, j=None):
    raw = [T.constant(1)] + [T.constant(0)] * 13
    raw[i] = 4 * u
    if j is not None:
        raw[j] = 4 * v
    co = quarter(raw)
    return tuple(p.compose(z, T.constant(1), *co[2:]) for p in polys)


def planes(polys, path):
    centers = json.loads(path.read_text(encoding="utf-8-sig"))
    combinations_needed = set(combinations(range(2, 14), 2)) - {(11, 13)}
    assert len(centers) == 65 and {(r[0], r[1]) for r in centers} == combinations_needed
    radius = Q(1, 10**36)
    bound = Q(0)
    for i, j, *nums in centers:
        assert len(nums) == 3 and all(type(n) is int for n in nums)
        q = [Q(n, 10**64) for n in nums]
        assert all(abs(t) > radius for t in q)
        center = [xi + radius * e for xi, e in zip(q, T.gens(), strict=True)]
        shifted = [p.compose(*center) for p in angular(polys, i, j)]
        units = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        jac = Matrix([[p.to_dict().get(t, 0) for t in units] for p in shifted])
        inv = jac.inv()
        for row, e in zip(inv.tolist(), T.gens(), strict=True):
            step = e - sum(t * p for t, p in zip(row, shifted, strict=True))
            coeffs = step.to_dict()
            assert not set(units).intersection(coeffs)
            # Constant plus full derivative majorant on [-1,1]^3.
            bound = max(bound, sum(max(1, sum(m)) * abs(r) for m, r in coeffs.items()))
    assert bound < 1
    print(
        "65 translated cube tests passed, score in units of 1e-40 at most",
        (bound * 10**40).__ceil__(),
    )
    f, g, w = angular(polys, 11, 13)
    assert f.gcd(g) == z and w.subs({0: 0}) == 8 * u - 2 * v


A = Ring.get(
    ["A", "L", "s"] + [f"Y{i}" for i in range(2, 14)] + [f"V{i}" for i in range(2, 14)]
)
aa, ll, ss, *aux = A.gens()
zero, one = A.constant(0), A.constant(1)
Y = [one, zero, *aux[:12]]
V = [zero, zero, *aux[12:]]


def raw(vel):
    return quarter([y + ss * dv for y, dv in zip(Y, vel, strict=True)])


def at(p, j):
    # Extract the exact s^j coefficient, using rational differentiation.
    for i in range(j):
        p = p.derivative(2) / (i + 1)
    return p.subs({2: 0})


def mapped(forms, co):
    return [p.compose(aa, ll, *co[2:]) for p in forms]


def specialize(p, index, value):
    vv = list(A.gens())
    vv[index] = value
    return p.compose(*vv)


def weighted(rows, weights, degrees, eta=1, flip=False):
    # Weighted initial forms. Negative weights are allowed. At eta=-1,
    # flip accounts for a=z*l^(-7) with l=eta*N^2.
    out = []
    for p, degree in zip(rows, degrees, strict=True):
        coeffs = {}
        for m, q in p.terms():
            n = sum(i * j for i, j in zip(m[:3], weights, strict=True))
            assert n <= degree
            if n == degree:
                key = (m[0], 0, *m[2:])
                coeffs[key] = coeffs.get(key, 0) + q * eta ** int(
                    m[1] + (m[0] if flip else 0)
                )
        out.append(A.from_dict(coeffs))
    return out


def exceptional(forms):
    # RREF with pivots (11,13) can still vary the row of loss 12.
    # Use ss=lambda, and reserve V13 as the independent coordinate mu.
    base = raw([zero] * 14)
    vel = [zero] * 11 + [4 * one, V[12], zero]
    r = [y + ss * dv for y, dv in zip(Y, vel, strict=True)]
    r[13] += 4 * V[13]
    rr = quarter(r)
    assert rr[:11] == base[:11] and rr[11] == base[11] + ss
    assert (
        rr[12] == base[12] + V[12] * ss / 4
        and rr[13] == base[13] - 3 * base[2] * ss + V[13]
    )
    f, g, j = mapped(forms, base)
    assert mapped(forms, rr) == [
        f,
        g - V[12] * ss / 2,
        j + (8 * ll**2 - 6 * aa + 5 * base[2]) * ss - 2 * V[13],
    ]
    top = weighted([f, g], (2, 1, 0), (10, 12))
    f0, g0 = [to_poly(p) for p in top]
    for lo, hi in [
        (-9, -8),
        (-1, Q(-1, 2)),
        (Q(-1, 4), Q(-1, 8)),
        (Q(-1, 20), Q(-1, 25)),
    ]:
        assert f0(lo) * f0(hi) < 0
    assert f0.gcd(f0.derivative()) == 1 and f0.gcd(g0) == Poly([0, 1])
    # With h != 0 the fifth branch has G~4 h l^3. Its F root exists at
    # both ends. The other four branches have G~const*l^12.
    h = base[9]
    assert weighted([f, g], (-7, 1, 0), (1, 3)) == [4 * aa - 2 * h, 12 * aa - 2 * h]
    assert f.degrees()[0] == 5 and f0[5] == 56
    print("Exceptional plane (11,13), including arbitrary V20, checked")


def raw_lines(forms):
    x, y = Y[2] / 2, Y[3] / 2
    assert (
        x * y - 4 * ((Y[5] - 2 * x * y) / 2) / 3
        == -(Y[5] - 7 * Y[2] * Y[3] / 8) * 2 / 3
    )
    vel = V.copy()
    vel[3] = zero
    vel[5] = 7 * Y[3] * V[2] / 8
    h2 = raw(vel)[9]
    assert h2.degrees()[2] == 3 and at(h2, 3) == -Q(7, 1024) * Y[3] * V[2] ** 3
    print("Cubic high-line coefficient checked")
    for n in (4, 6):
        vel = [zero] * n + [4 * one, *V[n + 1 :]]
        if n == 4:
            vel[5] = zero
        rr = raw(vel)
        assert rr[9].degrees()[2] <= 1
        # Impose the actual c9'=0 by solving for the raw velocity at loss 9.
        vel[9] -= 4 * at(rr[9], 1)
        co = raw(vel)
        assert co[9].degrees()[2] == 0
        assert at(co[n], 1) == 1
        f, g, _j = rows = mapped(forms, co)
        top = weighted(rows, (2, 1, n), (10, 12, 13))
        assert top == [p.compose(aa, ss, zero) for p in angular(forms, n)]
        assert f.degrees()[2] == (2 if n == 4 else 1)
        assert g.degrees()[2] == (3 if n == 4 else 2)
        assert at(g, int(g.degrees()[2])) == (-7 if n == 4 else 3)
        h = co[9]
        if n == 4:
            k = -3 * V[6] / 4 + 21 * Y[2] / 8
            assert at(co[8], 2) == -Q(3, 2) and at(co[10], 2) == k
            assert at(co[12], 3) == Q(7, 2) and not at(co[13], 3)
            assert weighted(rows, (-4, 1, 2), (4, 6, 7)) == [
                4 * aa - 2 * k * ss**2,
                12 * aa - 7 * ss**3,
                16 * aa,
            ]
            for e in (-1, 1):
                assert weighted(rows, (-14, 2, 1), (2, 6, 8), e, True) == [
                    e * (4 * aa - 2 * h) - 2 * k * ss**2,
                    e * (12 * aa - 2 * h),
                    16 * aa - 6 * h,
                ]
        else:
            t, mu = at(co[7], 1), at(co[10], 1)
            assert at(co[12], 2) == -Q(3, 2) and at(co[13], 2) == -3 * t
            assert weighted(rows, (-6, 1, 2), (2, 4, 5)) == [
                4 * aa - 2 * mu * ss,
                12 * aa + 3 * ss**2,
                16 * aa,
            ]
            assert weighted(rows, (-7, 1, 1), (1, 3, 4)) == [
                4 * aa - 2 * h - 2 * mu * ss,
                12 * aa - 2 * h,
                16 * aa - 6 * h,
            ]
            # Enforce mu=0 by solving at loss 10.
            assert mu.derivative(23) == Q(1, 4)
            mu0 = [specialize(p, 23, V[10] - 4 * mu) for p in rows]
            for e in (-1, 1):
                assert weighted(mu0, (-14, 2, 3), (2, 6, 8), e, True) == [
                    e * (4 * aa - 2 * h),
                    e * (12 * aa - 2 * h) + 3 * ss**2,
                    16 * aa - 6 * h,
                ]
        print(
            "All raw slice powers, degree bounds and signed inner limits passed for loss",
            n,
        )


def to_poly(p):
    pol = Poly()
    for m, q in p.terms():
        assert not any(m[1:])
        pol[int(m[0])] = q
    return pol


def determinant(m):
    if len(m) == 1:
        return m[0][0]
    return sum(
        (-1) ** i * q * determinant([row[:i] + row[i + 1 :] for row in m[1:]])
        for i, q in enumerate(m[0])
    )


def at_u(p, coord, mod):
    if not p:
        return Poly([])
    y = Poly()
    for (i, j, k), q in p.terms():
        assert k == 0
        y += q * coord ** int(j) * Poly([0, 1]) ** int(i)
    return y % mod


def tarski(poly, b, left=None, right=None):
    # Signs are evaluated by a rational signed remainder chain.
    chain = [poly, (poly.derivative() * b) % poly]
    assert chain[1]
    while chain[-1].degree():
        chain.append(-(chain[-2] % chain[-1]))
        assert chain[-1]

    def changes(point, side):
        seq = []
        for p in chain:
            v = (
                p(point)
                if point is not None
                else p.leading_coefficient() * side ** p.degree()
            )
            if v:
                seq.append(1 if v > 0 else -1)
        return sum(x != y for x, y in pairwise(seq))

    assert (left is None or poly(left)) and (right is None or poly(right))
    return changes(left, -1) - changes(right, 1)


def outer(forms, n):
    f, g, j = angular(forms, n)
    m = 3 if n == 4 else 2
    target = 15 if n == 4 else 10
    assert g.degrees()[1] == m and f.degrees()[1] == m - 1

    # The matrix represents multiplication by f in Q[z][u]/g.
    def block(t):
        assert t.degrees()[1] < m
        out = [Poly() for _ in range(m)]
        for (i, j, k), q in t.terms():
            assert k == 0
            out[int(j)][int(i)] = q
        return out

    def rem(t):
        lc = -7 if n == 4 else 3
        while t.degrees()[1] >= m:
            k = int(t.degrees()[1])
            leading = T.from_dict(
                {(i, j - m, r): q / lc for (i, j, r), q in t.terms() if j == k}
            )
            t = t - leading * g
        return t

    cols = [block(rem(f * u**k)) for k in range(m)]
    mat = list(map(list, zip(*cols, strict=True)))
    det = determinant(mat)
    assert det.degree() == target
    red = det.right_shift(m)
    assert red[0] and red.left_shift(m) == det
    assert red.gcd(red.derivative()) == 1
    # At nonzero roots use the adjugate row (an evaluation functional).
    for idx in range(m):
        adj = [
            (-1) ** (idx + k)
            * determinant(
                [row[:idx] + row[idx + 1 :] for row in mat[:k] + mat[k + 1 :]]
            )
            for k in range(m)
        ]
        gcd, scale, _ = adj[0].xgcd(red)
        if gcd == 1:
            break
    assert gcd == 1
    y = (adj[1] * scale) % red
    assert all((r * scale - y**i) % red == 0 for i, r in enumerate(adj))
    assert not at_u(f, y, red) and not at_u(g, y, red)
    jac = f.derivative(0) * g.derivative(1) - f.derivative(1) * g.derivative(0)
    tests = [at_u(p, y, red) for p in (jac, j)]
    assert all(test.gcd(red) == 1 for test in tests)
    cuts = [-20, -1, Q(-1, 3), Q(-1, 8), 0] if n == 4 else [-20, -10, -1, Q(-1, 5), 0]
    signs = []
    assert tarski(red, 1) == 4
    for low, high in pairwise(cuts):
        assert tarski(red, 1, low, high) == 1
        signs.append(tuple(tarski(red, p, low, high) for p in tests))
    assert signs == (
        [(-1, -1), (1, -1), (-1, -1), (1, -1)]
        if n == 4
        else [(1, -1), (-1, -1), (-1, -1), (1, 1)]
    )
    print("Loss", n, "degree", det.degree(), "zero order", m, "ordered (Jac,j)", signs)
    return sum(x * y for x, y in signs)


def jumps():
    # Here z,u are scaled coordinates, v denotes either kappa, mu or h.
    # The three ordinary (integer l-power) inner branches can all be
    # checked rationally without evaluating any sample input.
    unity = T.constant(1)

    def at_point(p, Z, U):
        return p.compose(Z, U, v)

    def jac(f, g):
        return f.derivative(0) * g.derivative(1) - f.derivative(1) * g.derivative(0)

    def root(f, g, j, Z, U, D, I):
        assert not at_point(f, Z, U) and not at_point(g, Z, U)
        assert at_point(jac(f, g), Z, U) == D and at_point(j, Z, U) == I

    U = 6 * v / 7
    Z = v * U**2 / 2
    root(4 * z - 2 * v * u**2, 12 * z - 7 * u**3, 16 * z, Z, U, -24 * v * U, 16 * Z)
    root(
        4 * z - 2 * v * u,
        12 * z + 3 * u**2,
        16 * z,
        -(v**2),
        -2 * v,
        -24 * v,
        -16 * v**2,
    )
    # On the third branch the second coordinate below is mu*u.
    # Restoring u multiplies this determinant by mu at both ends.
    f, g, j = 4 * z - 2 * v - 2 * u, 12 * z - 2 * v, 16 * z - 6 * v
    root(f, g, j, v / 6, -2 * v / 3, 24 * unity, -10 * v / 3)
    for eta in (-1, 1):
        # On each square-root branch replace kappa*u^2 or u^2 by a
        # new variable. The unscaled determinant has one further
        # multiplier, 2*kappa*u or 2*u, with opposite signs at the two roots.
        root(
            eta * (4 * z - 2 * v) - 2 * u,
            eta * (12 * z - 2 * v),
            16 * z - 6 * v,
            v / 6,
            -2 * eta * v / 3,
            24 * eta * unity,
            -10 * v / 3,
        )
        root(
            eta * (4 * z - 2 * v),
            eta * (12 * z - 2 * v) + 3 * u,
            16 * z - 6 * v,
            v / 2,
            -4 * eta * v / 3,
            12 * eta * unity,
            2 * v,
        )
    for a0, s0, f0, g0, power in [
        (2, 4, 10, 12, 13),
        (2, 6, 10, 12, 13),
        (-4, 2, 4, 6, 7),
        (-6, 2, 2, 4, 5),
        (-7, 1, 1, 3, 4),
    ]:
        assert (f0 + g0 - a0 - s0) % 2 == 0
        assert power % 2 == int(a0 != -7)
    print("All ordinary inner roots, orientation factors and cancelling pairs checked")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=HERE)
    ap.add_argument("--data", type=Path, default=HERE / "plane-vertical32.json")
    args = ap.parse_args()
    forms = polys(args.repo)
    planes(forms, args.data)
    exceptional(forms)
    raw_lines(forms)
    assert [outer(forms, n) for n in (4, 6)] == [0, 2]
    jumps()
    print("PASS")


if __name__ == "__main__":
    main()
