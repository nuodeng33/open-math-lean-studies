"""The remaining positive octant, retaining all six leading linear rows."""

from itertools import combinations

import h_half as hf
import sympy as sp
from h_mixed import affine, mixed_matrix, verify
from h_zero import d, r

if not __debug__:
    raise RuntimeError("Enable assertions.")


def adjusted(mat):
    # Columns theta, P, W, D, E, V0, v, 1.
    mat = mat.copy()
    mat[:, 3] += r * mat[:, 4]
    mat[:, 7] += r**3 * mat[:, 4] / 32 - 3 * r**2 * mat[:, 3] / 64
    return mat.applyfunc(sp.expand)


def subdivide(rect, goal, depth=0):
    if goal(rect):
        return 1
    assert depth < 36, rect
    a, b, c, e = rect
    if (depth % 2 == 0 or c == e) and a < b:
        j = (a + b) // 2
        assert a < j < b
        sub = [(a, j, c, e), (j, b, c, e)]
    else:
        j = (c + e) // 2
        assert c < j < e
        sub = [(a, b, c, j), (a, b, j, e)]
    return sum(subdivide(z, goal, depth + 1) for z in sub)


def boundary(m, box):
    # Append 4*theta/3-r*P-(-h)=0, order the last six as D,-E,-V0,-h,v,1.
    a = m[:, :4].row_join(-m[:, 4:6]).row_join(sp.zeros(6, 1)).row_join(m[:, 6:])
    a = a.col_join(sp.Matrix([[sp.Rational(4, 3), -r, 0, 0, 0, 0, -1, 0, 0]]))
    assert a.shape == (7, 9)
    p = sp.zeros(6)
    for i, j in combinations(range(6), 2):
        keep = [k for k in range(9) if k not in (i + 3, j + 3)]
        p[i, j] = (-1) ** (i + j) * a[:, keep].det(method="domain-ge")
        p[j, i] = -p[i, j]

    # At delta=4,r=1/2 the fifth row minus four times the second is 1=0.
    bad = (m[4, :] - 4 * m[1, :]).subs({d: 4, r: sp.Rational(1, 2)})
    assert bad == sp.Matrix([[0, 0, 0, 0, 0, 0, 0, 1]])
    l, u, c, e = box
    sides = [(l, u, c, c), (l, u, e, e), (l, l, c, e), (u, u, c, e)]
    counts = []
    for j, side in enumerate(sides):
        cnt = 0
        for i in range(5):
            row = [q for q in p[i, :] if q]
            if j == 2:
                factor = (2 * r - 1) ** (2 if i == 0 else 1)
                row = [sp.cancel(q.subs(d, 4) / factor) for q in row]
            coeffs = [hf.coeff(hf.from_sp(q)) for q in row if q]

            def mixed(z, coeffs=coeffs):
                return any(hf.positive(t, z) for t in coeffs) and any(
                    hf.positive(-t, z) for t in coeffs
                )

            cnt += subdivide(side, mixed)
        counts.append(cnt)
    print("Four signed-minor boundary counts:", counts)


def compact(m, box):
    def coeff(f):
        return hf.coeff(hf.from_sp(f)) if f else None

    def minors(cols):
        a = m[:, cols]
        return [
            coeff(a[rows, :].det(method="domain-ge"))
            for rows in combinations(range(6), len(cols))
        ]

    def signs(cols):
        out = []
        for rows in combinations(range(6), 4):
            if 1 not in rows or 4 in rows:
                continue
            a = m[rows, cols]
            cof = [
                (-1) ** j
                * a[:, [k for k in range(5) if k != j]].det(method="domain-ge")
                for j in range(5)
            ]
            th, pp, _, e, v = cof
            h = r * pp - 4 * th / 3
            triplet = [e, v, h] if cols[-1] == 5 else [e, -v, h]
            out.append([coeff(t) for t in triplet])
        return out

    # Solve rows 1,4 for P-rW and D.
    assert (m[[1, 4], 2] + r * m[[1, 4], 1]).applyfunc(sp.expand) == sp.zeros(2, 1)
    assert m[[1, 4], [0, 4, 5]] == sp.zeros(2, 3)
    den = coeff(m[[1, 4], [1, 3]].det())
    slope = coeff(-m[[1, 4], [1, 6]].det())
    basic = minors([0, 1, 2])
    center = minors([0, 1, 2, 6, 7])
    inside = [
        coeff(t)
        for t in (
            d - sp.Rational(1554, 100),
            sp.Rational(1665, 100) - d,
            r + d / 25 - sp.Rational(11647, 10000),
            sp.Rational(11678, 10000) - r - d / 25,
        )
    ]
    families = [(minors(c), signs(c)) for c in ([0, 1, 2, 5, 6], [0, 1, 2, 4, 5])]

    def check(z):
        def sign(t):
            if t is None:
                return 0
            if hf.positive(t, z):
                return 1
            if hf.positive(-t, z):
                return -1
            return 0

        if not (all(sign(t) == 1 for t in inside) or any(map(sign, center))):
            return False
        if sign(den) * sign(slope) < 0 and any(map(sign, basic)):
            return True
        for full, pairs in families:
            if not (
                any(map(sign, full))
                or any({1, -1}.issubset(set(map(sign, t))) for t in pairs)
            ):
                return False
        return True

    print("Center and compactness leaves:", subdivide(box, check))


if __name__ == "__main__":
    mat = mixed_matrix()
    hf.scale = 10**10
    hf.basis.cache_clear()
    verify(affine(mat), 1, 155400, 166500, 11647, 11678)
    mat = adjusted(mat)
    box = tuple(k * 10**7 for k in (4000, 17000, 450, 835))
    boundary(mat, box)
    compact(mat, box)
