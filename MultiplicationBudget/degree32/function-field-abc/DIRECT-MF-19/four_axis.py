"""Exact checks for the S4 axis of the real A index. Python 3.12+."""

import sympy as sp
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Enable assertions.")


def rows(idx):
    from a_shift_high import S, a, l

    P, D, W = idx.pp, idx.dd, idx.bb - 4 * l * idx.dd
    assert P.derivative(11) == W.derivative(11) == 0 and D.derivative(11) == 2
    assert P.derivative(13) == -2 and W.derivative(10) == 2
    assert W.derivative(12) == 2 * (3 * a - 4 * l * l - S[14])
    return P, D, W


def leads(idx):
    from a_shift_high import S, zero
    from a_vertical_degree import homogen, names, series, symbols

    a = names[6]
    P, D, W = rows(idx)
    f, g, r = [homogen(q, k) for q, k in zip((P, D, W), (10, 12, 13))]
    F, G, T = [sp.Poly(symbols(t[0]), a, domain=sp.QQ) for t in (f, g, r)]
    assert F.as_expr() == sp.expand(
        8 * a * (14 * a**4 + 140 * a**3 + 140 * a**2 + 28 * a + 1)
    )
    assert G.as_expr() == sp.expand(
        8 * a**2 * (42 * a**4 + 112 * a**3 - 350 * a**2 - 224 * a - 19)
    )
    assert T.as_expr() == sp.expand(
        32 * a**2 * (182 * a**4 + 154 * a**3 - 140 * a**2 - 42 * a - 1)
    )
    assert F.eval(0) == 0 and F.diff().eval(0) == 8
    roots = F.intervals(eps=sp.Rational(1, 10**6))
    assert len(roots) == 5 and roots[-1] == ((0, 0), 1)
    signs = []
    for (lo, hi), e in roots[:4]:
        assert e == 1 and hi < 0
        tests = F.diff(), G, T
        assert all(q.count_roots(lo, hi) == 0 for q in tests)
        signs.append(tuple(int(sp.sign(q.eval(lo))) for q in tests))
    assert signs == [(1, 1, 1), (-1, -1, -1), (1, 1, 1), (-1, -1, 1)]
    d = (
        -4 * S[7]
        + 2 * S[9] * S[14]
        + 2 * S[10] * S[13]
        + 2 * S[11] * S[12]
        - 3 * S[11] * S[14] ** 2 / 2
        - 3 * S[12] * S[13] * S[14]
        - S[13] ** 3 / 2
        + 5 * S[13] * S[14] ** 3 / 4
    )
    ax = [zero] * 10
    for j in range(1, 10):
        ax[j] = -series(f, ax)[j] / 8
    assert not any(series(f, ax))
    assert series(g, ax) == [zero] * 9 + [d]
    assert series(r, ax) == [zero] * 9 + [d / 2]
    assert sum(i * k for i, j, k in signs) == 2
    assert sum(i * j * k for i, j, k in signs) + 1 == 3
    print("Five real ends, two order-nine coefficients and both oriented sums checked.")
    return d


def samples(idx):
    P, D, W = rows(idx)
    for s, target in [
        ([i * i - 4 * i + 5 for i in range(15)], (5, 5, 2, 8)),
        ([0, 0, 0, 0, -1, -1, -4, 1, -3, -1, -4, 3, 0, -2, -2], (0, 4, 2, -2)),
    ]:
        signs = idx.ray.signed(s, P, W, D, idx.qq, 56)
        assert signs == target
        pt = idx.buildpt(dict(enumerate(s, 7)))
        assert idx.lcalc(pt) == 3 - signs[-1]
        for delta in (-1, 1):
            pt[11] = idx.Q(delta * 10**40)
            assert idx.lcalc(pt) == 3 - 2 * delta
        print("S4 test (D+,D-,total orientation,signed orientation):", signs)


if __name__ == "__main__":
    old = upstream()
    leads(old)
    samples(old)
