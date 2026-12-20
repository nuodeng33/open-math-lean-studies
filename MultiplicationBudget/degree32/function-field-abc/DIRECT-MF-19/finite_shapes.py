"""Exact finite-shape slope certificate for FINITE-SHAPES.md."""

from fractions import Fraction as Q

from normal import I, chart, grad, solve


def first_plane():
    """Recover the two affine coordinate directions by stationarity."""
    base = list(map(Q, [1, 0, 0, 0, 1, 1, 0, 3, -2, 0, 0] + [0] * 7))
    g0 = grad(base)[:7]

    def column(index):
        moved = base.copy()
        moved[index] += 1
        return [x - y for x, y in zip(grad(moved)[:7], g0)]

    matrix = list(zip(*(column(i) for i in range(11, 18))))
    z0 = solve(matrix, [-x for x in g0])[0]
    z_rs = [solve(matrix, [-x for x in column(i)])[0] for i in (9, 10)]
    uv_matrix = [[z[6] for z in z_rs], [z[5] for z in z_rs]]

    def point(u, v):
        r, s = solve(uv_matrix, [u, v])[0]
        src = base.copy()
        src[9:11] = r, s
        src[11:] = [c + r * a + s * b for c, a, b in zip(z0, *z_rs)]
        assert not any(grad(src))
        return src[11:], dict(zip(I, chart(src)[7:]))

    return point


def residual(q, d, f, z, target):
    # The remaining fixed shape parameters may be chosen freely for these
    # high-row tests. Use the original circuit chart for all eleven rows.
    src = [q, d, f, Q(2), Q(3), Q(5), Q(7), Q(0), Q(0), Q(0), Q(0), *z]

    def rows():
        return dict(zip(I, chart(src)[7:]))

    initial = rows()
    src[7] = (initial[13] - target[13]) / (2 * q)
    src[8] = (initial[14] - target[14]) / (2 * q)
    src[9] = target[12] - rows()[12]
    src[10] = target[8] - rows()[8]
    out = {i: val - target[i] for i, val in rows().items()}
    assert all(out[i] == 0 for i in (14, 13, 12, 8))
    return out


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    point = first_plane()
    offsets = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (0, 2)]
    plane = {key: point(*key) for key in offsets}
    for q in map(Q, (2, 3, 4, 5)):
        k = q * q
        t = (k - 1) / (k + 1)
        d, f = -t, Q(0)
        values = {key: residual(q, d, f, *plane[key]) for key in offsets}
        o, u, v, uv, uu, vv = [values[key] for key in offsets]
        assert u[11] == v[11] == o[11]
        p = (v[10] - o[10]) * (1 - t) / t
        g = (u[9] - o[9]) * (1 - t) / t
        assert p == (10 * t - 2) / 3 and g == Q(8, 3)
        for i in I:
            assert uu[i] - 2 * u[i] + o[i] == vv[i] - 2 * v[i] + o[i] == 0
            mixed = uv[i] - u[i] - v[i] + o[i]
            assert mixed == (-(k - 1) ** 2 / (2 * k) if i == 3 else 0)
    # Degrees proved in the note are at most one and two, respectively.
    print("P=(10*t-2)/3, Q=8/3; six affine rows; mixed R3 coefficient verified.")


if __name__ == "__main__":
    main()
