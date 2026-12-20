"""Positive Q in the quartic H scale."""

from functools import lru_cache

import h_half as h
import sympy as sp
from flint import fmpq as Q
from h_zero import d, r
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Enable assertions.")

h.scale = 10**10
h.basis.cache_clear()


def initial(old):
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
    M0 = sh.M.compose(*args)
    args[10] = 2 * sh.S[3] - M0.subs({i: 0 for i in (5, 6, 14, 17, 18)})
    cut = {j: 0 for j in (5, 6, 14, 17, 18)}
    C = M0.derivative(5).subs(cut)
    hh = [sh.one]
    for i in range(1, 11):
        val = args[23 - i].subs(cut) if i > 1 else sh.zero
        hh.append((val - sum((hh[j] * hh[i - j] for j in range(1, i)), sh.zero)) / 2)
    assert C == hh[10] / 2
    vals = list(sh.ctx.gens())
    vals[13] = 5 * sh.S[6] - 4 * C
    assert C.compose(*vals) == sh.S[6]
    args = [t.compose(*vals) for t in args]

    rows = list(sh.ee)
    rows[4] = sh.mix
    rows[6] = sh.twin + 2 * sh.q * sh.ee[4] + (sh.q + sh.b) * sh.ee[5]
    rows.extend([sh.B, sh.L, sh.L - sh.q * sh.u - sh.p * sh.w])
    rows = [f.compose(*args) for f in rows]
    k, _, w, _, _, beta, _ = sh.ctx.gens()[:7]
    rows[4] -= k * w * y0 * rows[2]
    rows[5] += k * w * y0 * rows[2]
    rows[6] -= k * w * (5 * beta * y0 / 4 - y0**2 / 8 - x0**3 / 32) * rows[2]
    parts = []
    for f, n, j in zip(
        rows, [5, 8, 9, 8, 14, 14, 14, 0, 2, 2], [3, 2, 1, 3, 3, 3, 4, 3, 3, 3]
    ):
        coeff = {}
        for m, coef in f.terms():
            pwr = (
                n
                - sum(i * b for i, b in zip([2, 2, 3, 3, 6, 0, -1], m))
                + m[18]
                - m[10]
                - m[13]
                - 2 * m[34]
            )
            unit = (
                2 * m[1]
                + m[2]
                + m[5]
                + 2 * m[6]
                + 3 * (m[18] + m[10] + m[14] + m[34])
                + 2 * (m[13] + m[17])
                - j
            )
            assert pwr >= 0 and pwr + unit >= 0
            if pwr + unit == 0 and not m[16]:
                coeff[m] = coef
        parts.append(old.gg.symbols(sh.ctx.from_dict(coeff)))

    k, u, w, ell, g, beta, p = old.names[:7]
    alpha = sp.Integer(-4)
    t, P, W, U, D, E, V, v = sp.symbols("theta P W U D E V v")
    x, y = old.names[21], old.names[20]
    vals = {
        ell: 1,
        old.names[13]: alpha * U**2 * v / k,
        old.names[34]: 0,
        old.names[18]: k * alpha * U**3 * t,
        old.names[10]: alpha * U**3 * V / k + y * x**2 * alpha * U**2 * D / 32,
        old.names[14]: alpha * U**3 * E,
        old.names[17]: alpha * U**2 * D,
        u: k * alpha * U**2 * W,
        w: U,
        beta: r * U,
        p: k * alpha * U**2 * P,
    }
    g0 = 1 - r / 2 + d * (4 - 3 * r) / 8
    assert sp.expand(parts[2].subs(vals) - 2 * U * (g - g0.subs(d, k**3))) == 0
    vals[g] = g0.subs(d, k**3)
    eqs = []
    for i, n in enumerate([3, 2, 1, 3, 3, 3, 4]):
        if i != 2:
            eqs.append(sp.expand(parts[i].subs(vals) / (k * alpha * U**n)))
    eqs[5] -= k * y * x**2 * eqs[1] / (32 * U)
    base = h.initial(old)
    qcol = sp.Matrix([0, 1, r, -4, 4, 4 - 8 * r])
    vcol = sp.Matrix(
        [
            -r,
            4,
            6 * r - 4,
            -3 * d * r**2 / 8 + 17 * d * r / 4 - 3 * d - r**2 / 2 + 6 * r - 18,
            -3 * d * r + 2 * d - 4 * r + 16,
            9 * d * r**2 / 2 - 5 * d * r / 2 + 6 * r**2 - 26 * r + 8,
        ]
    )
    m = base[:, :3].row_join(base[:, 3] + r * base[:, 4]).row_join(base[:, 4:6])
    m = m.row_join(vcol).row_join(qcol)
    m = m.row_join(base[:, 6] - 3 * r**2 * base[:, 3] / 64 - r**3 * base[:, 4] / 64)
    m = m.applyfunc(sp.expand)
    s12, s8 = old.names[19], old.names[15]
    s5, s4, s2 = old.names[12], old.names[11], old.names[9]
    q14 = quarter(x, y, s12, s8, s5, s4, s2)
    R = old.names[30] - 3 * (x * old.names[32] + y * old.names[33]) / 4
    coords = [t, P, W, D, E, V, v, k**2 * q14 / U**2, 1]
    chk = (
        sp.Matrix(eqs)
        - sp.Matrix([-R / (4 * U**3), 0, 0, 0, 0, 0])
        - m.subs(d, k**3) * sp.Matrix(coords)
    )
    assert all(not sp.expand(f) for f in chk)
    print("First forms and both extra columns checked.")
    return m


def split(box, goal, level=0):
    if goal(box):
        return 1
    a, b, c, e = box
    assert level < 72, box
    if (not level % 2 or c == e) and a < b:
        mid = (a + b) // 2
        assert a < mid < b
        sub = [(a, mid, c, e), (mid, b, c, e)]
    else:
        mid = (c + e) // 2
        assert c < mid < e
        sub = [(a, b, c, mid), (a, b, mid, e)]
    return sum(split(z, goal, level + 1) for z in sub)


def sign(p, box):
    if p and h.positive(p, box):
        return 1
    if p and h.positive(-p, box):
        return -1
    return 0


def coeff(p):
    return h.coeff(p) if p else None


def det(m):
    return h.from_sp(m.det(method="domain-ge"))


def quarter(x, y, s12, s8, s5, s4, s2):
    return (
        192 * s12 * y**2 * x**2
        - 48 * s12 * x**5
        - 112 * y**4 * x
        - 124 * y**2 * x**4
        + 1024 * y**2 * s8
        - 4096 * y * s5
        + 17 * x**7
        + 256 * x**3 * s8
        - 4096 * x * s4
        + 16384 * s2
    ) / 65536


def residue_identity():
    X, a, b, c, ea, eb, ec, ed, ef = sp.symbols("X a b c ea eb ec ed ef")
    base = X**4 + a * X**2 + b * X + c
    S = sp.Poly(base**4 + ea * base**2 + eb * base + ec * X**2 + ed * X + ef, X)
    x, y, s12, s8, s5, s4, s2 = [S.nth(i) for i in [14, 13, 12, 8, 5, 4, 2]]
    assert sp.expand(quarter(x, y, s12, s8, s5, s4, s2) - ec / 4) == 0


def cramer(m):
    # Solve for theta,P,W,D,E,V,Hbar using (-v,Q,1) as the right side.
    a = m[:, :8].row_join(sp.zeros(6, 1)).row_join(m[:, 8])
    a = a.col_join(sp.Matrix([[sp.Rational(4, 3), -r, 0, 0, 0, 0, 0, 0, -1, 0]]))
    a[:, 6] = -a[:, 6]
    sel = [0, 1, 2, 3, 4, 5, 8]
    G = det(a[:, sel])

    def col(i, j):
        keep = sel[:]
        keep[sel.index(i)] = j
        return -det(a[:, keep])

    return G, [[col(i, j) for j in (6, 7, 9)] for i in (3, 4, 5, 8)]


def proof(m):
    G, (D, E, V, H) = cramer(m)
    a, b, c, e = [k * (h.scale // 100) for k in (1700, 25000, 75, 87)]
    box = (a, b, c, e)
    sides = [(a, a, c, e), (b, b, c, e), (a, b, c, c), (a, b, e, e)]
    sg, sq = coeff(G), coeff(D[1])
    print("Main minors", split(box, lambda z: h.positive(sg, z) and h.positive(sq, z)))

    @lru_cache(None)
    def tests(t):
        # H+t E + t^2 V/2, with t an integer multiple of 1/100.
        return [
            coeff(-20000 * hi - 200 * t * ei - t * t * vi)
            for hi, ei, vi in zip(H, E, V)
        ]

    numerators = (
        -70,
        -59,
        -54,
        -53,
        23,
        27,
        32,
        36,
        41,
        47,
        52,
        58,
        66,
        72,
        78,
        83,
        87,
        93,
        99,
        107,
        116,
        122,
        128,
        129,
        136,
        137,
        147,
        172,
    )

    def bound(z):
        for t in numerators:
            if all(h.positive(i, z) for i in tests(t)):
                return True
        return False

    print("Boundary", [split(z, bound) for z in sides])

    def cross(L):
        num = L[2] * D[1] - D[2] * L[1]
        ans = num / G
        assert G * ans == num
        return ans

    f, g, hh = map(cross, (E, V, H))
    dx, rx = 295069348770, 7915862880
    small = (dx - 10**5, dx + 10**5, rx - 100, rx + 100)
    assert a < small[0] < small[1] < b and c < small[2] < small[3] < e
    ff, gg = coeff(f), coeff(g)

    def close(z):
        return (
            sign(ff, z)
            or sign(gg, z)
            or (
                small[0] < z[0]
                and z[1] < small[1]
                and small[2] < z[2]
                and z[3] < small[3]
            )
        )

    print("Isolated", split(box, close))
    assert h.positive(coeff(-D[2]), small) and h.positive(coeff(hh), small)
    x0, y0 = Q(dx, h.scale), Q(rx, h.scale)
    fx, fy = [f.derivative(i)(x0, y0) for i in range(2)]
    gx, gy = [g.derivative(i)(x0, y0) for i in range(2)]
    jac = fx * gy - fy * gx
    assert jac
    for i, val in enumerate([(gy * f - fy * g) / jac, (fx * g - gx * f) / jac]):
        for j in (0, 1):
            edge = list(small)
            edge[2 * i] = edge[2 * i + 1] = small[2 * i + j]
            assert sign(coeff(val), edge) == 2 * j - 1
    print("Anchor degree checked.")


if __name__ == "__main__":
    residue_identity()
    proof(initial(upstream()))
