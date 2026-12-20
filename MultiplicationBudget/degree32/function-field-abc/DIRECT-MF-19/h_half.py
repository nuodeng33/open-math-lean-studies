"""Bernstein checks for the two sign triangles above H M0 positive."""

from functools import lru_cache
from itertools import permutations
from math import comb

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx, fmpz_mat
from h_zero import d, leading_matrix, r
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Enable assertions.")

ring = fmpq_mpoly_ctx.get(("delta", "r"))
x, y = ring.gens()
scale = 10**6


def initial(old, p_axis=False, keep_other=False):
    """Both anisotropic weight limits, keeping the other slope at weight zero."""
    import a_shift_high as sh

    x0, y0, s = sh.S[14], sh.S[13], sh.S[12]
    args = list(sh.ctx.gens())
    args[5], args[6] = (y0 - sh.b) / 4, (x0 - sh.a) / 4
    args[18] += 3 * (x0 * y0 - sh.a * sh.b) / 4
    args[16] = 2 * sh.S[9] + 3 * s * y0 / 4 - 3 * y0 * x0**2 / 32
    args[17] = 2 * sh.S[10] + 3 * s * x0 / 4 + 3 * y0**2 / 8 - 7 * x0**3 / 32
    args[14] += (
        args[17] * y0 / 2
        - 3 * s * x0 * y0 / 8
        - y0**3 / 8
        + y0 * x0**3 / 32
        + x0 * args[16] / 2
    )
    cut = (5, 6, 14, 16, 17, 18)
    if keep_other:
        cut = (5, 6, 14, 16 if p_axis else 17, 18)
    args[10] = 2 * sh.S[3] - sh.M.compose(*args).subs({i: 0 for i in cut})
    assert args[10].derivative(10) == 1
    rows = list(sh.ee)
    rows[4] = sh.mix
    if p_axis:
        rows[6] += 2 * sh.p * sh.ee[4] + (sh.p - sh.a) * sh.ee[5]
        rows[1], rows[2] = rows[2], rows[1]
    else:
        rows[6] = sh.twin + 2 * sh.q * sh.ee[4] + (sh.q + sh.b) * sh.ee[5]
    rows.extend([sh.B, sh.L, sh.L - sh.q * sh.u - sh.p * sh.w])
    rows = [f.compose(*args) for f in rows]
    k, u, w, _, _, beta, p = sh.ctx.gens()[:7]
    if p_axis:
        rows[5] += k * u * y0 * x0 * rows[2] / 4
        rows[6] -= k * u * y0 * (x0**2 / 32 - 5 * p * x0 / 16) * rows[2]
        wt = [6, 8, 4, 9, 18, -5, -1]
        slope, other = 16, 17
    else:
        rows[4] -= k * w * y0 * rows[2]
        rows[5] += k * w * y0 * rows[2]
        rows[6] -= k * w * (5 * beta * y0 / 4 - y0**2 / 8 - x0**3 / 32) * rows[2]
        wt = [6, 4, 8, 9, 18, -1, -5]
        slope, other = 17, 16
    wt += [0] * 28
    wt[18], wt[14], wt[slope] = -6, -3, -2
    # With keep_other, the other slope can stay bounded away from zero.
    parts = []
    v = [2, 3, 2, 3, 6, -1, 0] if p_axis else [2, 2, 3, 3, 6, 0, -1]
    for row_id, (f, top, n) in enumerate(
        zip(
            rows,
            [12, 22, 26, 21, 39, 39, 38, -3, 3, 3],
            [5, 8, 9, 8, 14, 14, 14, 0, 2, 2],
        )
    ):
        out = {}
        for m, c in f.terms():
            order = sum(i * j for i, j in zip(wt, m))
            assert order <= top
            j = n - sum(i * e for i, e in zip(v, m)) + m[18] - m[10]
            if keep_other:
                assert 0 <= j <= top - order
                assert order < top or not m[other]
                if p_axis:
                    # s=sqrt(abs(Dp)), a=sqrt(abs(y)), t=(H/s**5)*s**2*a*unit.
                    e = j + m[10]
                    ay = m[2] + m[5] + m[18] + m[16] + m[14] + m[20] - int(row_id != 2)
                    lu = (
                        m[1]
                        + 2 * m[2]
                        + m[6]
                        + 2 * m[5]
                        + 3 * m[18]
                        + 2 * m[16]
                        + 3 * m[14]
                        - [3, 2, 1, 3, 3, 3, 4, 3, 3, 3][row_id]
                    )
                    es = 2 * e + lu + m[10]
                    ea = e - lu + 2 * ay
                    assert es == top - order - j and es >= 0
                    # Also valid when t/s^2 = H*a/s^5 tends to zero.
                    assert es + 2 * (ea - e) >= 0
                    if e:
                        assert es + 2 * ea >= 2
                    else:
                        assert ea >= 0 and not es
            if order == top and m[other] == 0:
                # Net exponent of t/N^3 after the definition of V.
                assert j == 0
                out[m] = c
        parts.append(old.gg.symbols(sh.ctx.from_dict(out)))
    k, u, w, ell, g, beta, p = old.names[:7]
    if p_axis:
        u, w, beta, p = w, u, p, beta
    alpha = old.names[20] if p_axis else sp.Integer(-4)
    t, P, W, U, A, C, V = sp.symbols("theta P W U A C V")
    g0 = 1 - r / 2 + d * (4 - 3 * r) / 8
    vals = {
        ell: 1,
        old.names[18]: k * alpha * U**3 * t,
        old.names[10]: alpha * U**3 * V / k,
        old.names[14]: alpha * U**3 * (C - r * A - r**3 / 32),
        old.names[slope]: alpha * U**2 * (A + 3 * r**2 / 64),
        u: k * alpha * U**2 * W,
        w: U,
        beta: r * U,
        p: k * alpha * U**2 * P,
    }
    assert sp.cancel(parts[2].subs(vals) - 2 * U * (g - g0.subs(d, k**3))) == 0
    L0 = t - C / 2
    for row, goal in zip(
        parts[7:],
        [alpha * U**3 * C, k * alpha * U**3 * L0, k * alpha * U**3 * (L0 - r * W - P)],
    ):
        assert sp.cancel(row.subs(vals) - goal) == 0
    vals[g] = g0
    eqs = []
    for i, n in enumerate([3, 2, 1, 3, 3, 3, 4]):
        if i == 2:
            continue
        f = sp.Poly(sp.cancel(parts[i].subs(vals) / (k * alpha * U**n)), k)
        assert all(e % 3 == 0 for (e,) in f.monoms())
        eqs.append(sum(v * d ** (e // 3) for (e,), v in f.terms()))
    mat, rhs = sp.linear_eq_to_matrix(eqs, [t, P, W, A, C, V])
    mat = mat.row_join(-rhs)
    if p_axis:
        mat[4, :] *= -1
        mat[3, :] -= r * g0 * mat[1, :] + mat[4, :]
    return mat.applyfunc(sp.expand)


def matrix():
    old = upstream()
    m = initial(old)
    assert (initial(old, True) - m).applyfunc(sp.expand) == sp.zeros(6, 7)
    core = leading_matrix(old)
    col = sp.Matrix(
        [
            -1,
            0,
            2,
            1 - r / 2 + d * (4 - 3 * r) / 8,
            0,
            3 * d * r / 2 - 3 * d / 2 + 2 * r - 6,
        ]
    )
    expect = core[:, :5].row_join(col).row_join(core[:, 5])
    assert (m - expect).applyfunc(sp.expand) == sp.zeros(6, 7)
    print("Both axes and their six-row matrices checked.")
    return m


def from_sp(poly):
    return ring.from_dict({m: Q(str(c)) for m, c in sp.Poly(poly, d, r).terms()})


def det(m):
    return sum(
        (-1 if i > j else 1)
        * (-1 if i > k else 1)
        * (-1 if j > k else 1)
        * m[0][i]
        * m[1][j]
        * m[2][k]
        for i, j, k in permutations(range(3))
    )


def polynomials(m):
    T, P, W, A, C, V, G = [
        from_sp(
            (-1) ** i * m[:, [j for j in range(7) if j != i]].det(method="domain-ge")
        )
        for i in range(7)
    ]
    assert all(
        not sum(from_sp(a) * b for a, b in zip(row, [T, P, W, A, C, V, G]))
        for row in m.tolist()
    )
    D = A + 3 * y**2 * G / 64
    B = C - y * A - y**3 * G / 32
    H = y * P - 4 * T / 3
    L = T - C / 2
    M = L - y * W - P
    JL = 2 * W * T + M * L
    JP = 2 * W * T + 2 * M * (y * W + P) + 3 * M**2

    def row(f, n, k):
        return [f.derivative(i) * G - k * f * G.derivative(i) for i in range(2)] + [
            n * f
        ]

    J = det([row(D, 2, 1), row(B, 3, 1), row(V * H, 6, 2)])
    return D, B, H, G, V, W, M, JL, JP, J


@lru_cache(None)
def basis(n, a, b):
    return fmpz_mat(
        [
            [
                scale ** (n - i)
                * sum(
                    comb(i, j) * a ** (i - j) * b**j * comb(n - i, k - j)
                    for j in range(max(0, k + i - n), min(k, i) + 1)
                )
                for i in range(n + 1)
            ]
            for k in range(n + 1)
        ]
    )


def coeff(f):
    n, m = map(int, f.degrees())
    mat = fmpz_mat(n + 1, m + 1)
    from math import lcm

    h = lcm(*(int(c.q) for c in f.coeffs()))
    for (i, j), c in f.terms():
        mat[int(i), int(j)] = int(c * h)
        assert mat[int(i), int(j)] == c * h
    return mat


def positive(A, box):
    a, b, c, d0 = box
    mat = basis(A.nrows() - 1, a, b) * A * basis(A.ncols() - 1, c, d0).transpose()
    return all(u > 0 for u in mat.entries())


def run(polys, eta):
    if eta < 0:
        slope = 0
        l, h, lo, hi, cut = 15000000, 15300000, 813500, 815500, 815300
    else:
        slope = Q(7, 100000)
        l, h, lo, hi, cut = 108000000, 174000000, 818440, 827440, 826420
    D, B, H, G, V, W, M, JL, JP, J = [f.compose(x, y + x * slope) for f in polys]
    f, g, h0 = [coeff(-eta * f) for f in (D, B, H)]
    # Positive f,g,h0 are the allowed signs. Each boundary arc excludes one.
    if eta < 0:
        assert positive(-f, (l, l, lo, hi))
        assert positive(-g, (l, h, hi, hi))
        assert positive(-g, (h, h, cut, hi))
        assert positive(-h0, (h, h, lo, cut))
        assert positive(-h0, (l, h, lo, lo))
    else:
        assert positive(-f, (l, l, lo, hi))
        assert positive(-g, (l, h, lo, lo))
        assert positive(-g, (h, h, lo, cut))
        assert positive(-h0, (h, h, cut, hi))
        assert positive(-h0, (l, h, hi, hi))
    tests = [coeff(t0) for t0 in (-G, -eta * V, -W, M, -eta * JL, JP, eta * J)]

    def verify(box, depth=0):
        a, b, c, d0 = box
        sg = [positive(i, box) for i in [f, g, h0]]
        if any(sg) and (
            any(positive(-i, box) for i in [f, g, h0])
            or all(positive(i, box) for i in tests)
        ):
            return 1
        if depth > 13:
            print(box, sg, [positive(i, box) for i in tests])
            raise AssertionError("max depth")
        ab = (a + b) // 2
        cd = (c + d0) // 2
        return sum(
            verify((x0, x1, y0, y1), depth + 1)
            for x0, x1 in [(a, ab), (ab, b)]
            for y0, y1 in [(c, cd), (cd, d0)]
        )

    n = verify((l, h, lo, hi))
    assert n == (49 if eta < 0 else 127)
    print("eta", eta, "leaves", n, flush=True)


if __name__ == "__main__":
    polys = polynomials(matrix())

    for sgn in [-1, 1]:
        run(polys, sgn)
