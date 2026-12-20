"""Exact third order chart and minimax checks for Q0-CUSPS.md."""

from flint import nmod_mat as Mat
from flint import nmod_poly as Poly
from six_cross import P, q0_arc, residual, target

if not __debug__:
    raise RuntimeError("Use assertions.")


def point(shift, delta, L):
    base = [(i + 1) ** 2 + 7 for i in range(26)]
    base[0] = (base[0] + shift) % P
    base[2] = (base[2] + L) % P
    base[25] = (base[25] + delta - L * base[15] ** 2) % P

    def img(dx):
        return target([Poly([i, j], P) for i, j in zip(base, dx)] + [Poly([], P)], "Q0")

    zero = [0] * 26
    old = residual(img(zero))[1]
    base[19] = (base[19] - old * pow(2 * base[15], -1, P)) % P
    tau, I = residual(img(zero))
    assert tau and not I
    assert base[15] and base[23]
    return base, img


def chart(shift, delta, L):
    base, img = point(shift, delta, L)
    zero = [0] * 26
    mat = Mat(
        [
            [int(g[1]) for g in img([int(i == j) for i in range(26)])[1:]]
            for j in range(26)
        ],
        P,
    )
    inv = mat.inv()
    co = []
    for j in range(1, 4):
        raw = q0_arc(base, *co, zero, order=4)
        dp = Mat([[-int(g[j]) for g in raw[1:]]], P) * inv
        co.append([int(dp[0, i]) for i in range(26)])
    sol = q0_arc(base, *co, order=4)
    assert all(g.degree() <= 0 for g in sol[1:])
    return sol[0]


def interp(vals):
    Y = Poly([], P)
    x = Poly([0, 1], P)
    for i, w in enumerate(vals):
        out = Poly([int(w)], P)
        for j in range(len(vals)):
            if i != j:
                out = out * (x - j) * pow(i - j, -1, P)
        Y += out
    return Y


def verify(L):
    slope = -2 * (16**2 + 7) ** 2 * (24**2 + 7)
    pts = []
    for delta in range(6):
        g = chart(0, delta, L)
        shift = -int(g[1]) * pow(slope, -1, P) % P
        f = chart(shift, delta, L)
        assert f[1] == 0
        pts.append((shift, f[2], f[3]))
    a, b, c = [interp(row) for row in zip(*pts)]
    assert (a.degree(), b.degree(), c.degree()) == (2, 3, 4)
    assert b.gcd(c).degree() == b.gcd(b.derivative()).degree() == 0
    print("S2 increment", L, "critical shift, quadratic and cubic at criticality")
    print(a, b, c)
    return b


def check_shifts():
    def target_labels(shift, delta, L):
        source, img = point(shift, delta, L)
        y = img([0] * 26)
        assert all(
            int(g[0]) == int(h[0]) for g, h in zip(y, q0_arc(source, [0] * 26, order=4))
        )
        Y = {i: int(g[0]) for i, g in zip((3, *range(5, 31)), y)}
        S = [0] * 16 + [1]

        def sq(i):
            return sum(S[j] * S[i - j] for j in range(max(0, i - 16), min(16, i) + 1))

        for i in range(14, -1, -1):
            S[i] = (Y[i + 16] - sq(i + 16)) * pow(2, -1, P) % P
        return S[:15] + [(Y[i] - sq(i)) % P for i in (3, *range(5, 16))]

    base = target_labels(0, 0, 0)
    for delta, L, shift in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (14, 11, 7)):
        vals = target_labels(shift, delta, L)
        diff = [(i - j) % P for i, j in zip(vals, base)]
        expected = [0] * 27
        expected[0] = shift
        expected[2] = L
        expected[15] = (base[13] - 4 * (24**2 + 7)) * delta % P
        expected[17] = delta
        assert diff == expected


if __name__ == "__main__":
    check_shifts()
    first, second = verify(0), verify(1)
    assert first.gcd(second).degree() == 0
    print("Simple folds away from three algebraic cusps. No S2-independent cusp.")
