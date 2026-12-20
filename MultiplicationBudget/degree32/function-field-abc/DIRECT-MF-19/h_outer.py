"""Exact simultaneous growth exponents for the two H charts."""

from h_zero import check, leading_matrix
from radial_six import upstream


def weights(p_axis):
    import a_shift_high as sh

    a = list(sh.ctx.gens())
    x, y, s = sh.S[14], sh.S[13], sh.S[12]
    # Coordinates 5,6,14,16,17,18 now denote q,p,b*,Dp,Dq,T.
    a[5], a[6] = (y - sh.b) / 4, (x - sh.a) / 4
    a[18] += 3 * (x * y - sh.a * sh.b) / 4
    a[16] = 2 * sh.S[9] + 3 * s * y / 4 - 3 * y * x**2 / 32
    a[17] = 2 * sh.S[10] + 3 * s * x / 4 + 3 * y**2 / 8 - 7 * x**3 / 32
    a[14] += (
        a[17] * y / 2 - 3 * s * x * y / 8 - y**3 / 8 + y * x**3 / 32 + x * a[16] / 2
    )
    assert sh.T.compose(*a) == sh.S[11]
    rows = sh.ee.copy()
    rows[4] = sh.mix
    if p_axis:
        rows[6] += 2 * sh.p * sh.ee[4] + (sh.p - sh.a) * sh.ee[5]
        rows[1], rows[2] = rows[2], rows[1]
        powers = [2, 3, 2, 3, 6, -1, 0]
        c, d = 10, 4
    else:
        rows[6] = sh.twin + 2 * sh.q * sh.ee[4] + (sh.q + sh.b) * sh.ee[5]
        powers = [2, 2, 3, 3, 6, 0, -1]
        c, d = 13, 6
    rows += [sh.B, sh.L, sh.T, sh.L - sh.q * sh.u - sh.p * sh.w]
    orders = [5, 8, 9, 8, 14, 14, 14, 0, 2, -1, 2]
    S = [
        4,
        2 if p_axis else 3,
        3 if p_axis else 2,
        1,
        2,
        1,
        1,
        0,
        1,
        int(not p_axis),
        int(p_axis),
        0,
        1,
        0,
        0,
    ]
    R = [5, 0, 5, 5, 4, 5, 4, 4, 3, 4, 3, 3, 2]
    h = [0] * 7 + S + R
    count = 0
    # Additional q-axis estimate with S13 normalized to +1 or -1.
    margin = []
    for i, row in enumerate(rows):
        f = row.compose(*a)
        if i == 2:
            assert f.derivative(4) == 2 * (sh.u if p_axis else sh.w)
        for m in f.monoms():
            count += 1
            m = list(map(int, m))
            assert not m[23]  # R4
            e = orders[i] + m[18] - sum(v * z for v, z in zip(powers, m))
            b = sum(v * z for v, z in zip(h, m))
            assert 0 <= b <= e
            if p_axis:
                j = m[2] + m[5] + sum(m[8:22:2]) + sum(m[22:35:2]) - int(i != 2)
                assert j >= 0 and j % 2 == 0
            else:
                j = m[20]
            if not p_axis and e:
                # Dp, Dq, b*, T and y have their own scales.
                size = sum(
                    m[k] * (23 - k if k < 22 else 51 - k)
                    for k in range(7, 35)
                    if k not in (14, 16, 17, 18, 20)
                )
                margin.append(22 * e + 33 * m[20] + 11 * m[16] - size - 6 * int(i == 2))
            v = 2 * m[21] + 3 * j
            if not e:
                assert v <= d
            else:
                assert v + d * int(i == 2) <= c * e
    if not p_axis:
        assert min(margin) == 9
        print("Normalized q-axis secondary margin:", min(margin))
    print("p" if p_axis else "q", "simultaneous weights checked on", count, "terms.")

    # Corollary for M growing with x,y,H bounded and y bounded away from 0.
    # The columns stand for S0,R12,R10,R8,R6. Physical growth at N<=M^(1/2).
    for label in [7, 31, 29, 27, 25]:
        w = 23 - label if label < 22 else 51 - label
        if p_axis:
            assert 2 * h[label] + w - 3 * (w % 2) > w
        else:
            assert 2 * (w + 5 * h[label]) > 3 * w
    for i, degree in ((7, 3), (9, 2), (10, 2)):
        assert 2 * degree < 16 - i


if __name__ == "__main__":
    old = upstream()
    mq = leading_matrix(old)
    check(mq)
    for p in [False, True]:
        weights(p)
