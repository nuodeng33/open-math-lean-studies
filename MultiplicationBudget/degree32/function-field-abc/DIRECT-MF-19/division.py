"""Exact coefficient and resultant checks for DIVISION.md. Python-flint 0.9.0."""

from flint import fmpq, fmpq_mpoly_ctx

names = [
    "a",
    "b",
    "L",
    "u",
    "w",
    "g",
    "v",
    "n",
    "t",
    "eta",
    "K",
    "z",
    "y",
    "x",
    "s12",
    "s10",
    "s9",
    "s7",
    "s8",
    "s6",
    "s5",
    "s4",
    "s3",
    "s2",
    "s1",
    "s0",
    "B15",
    "B14",
    "B13",
    "B12",
    "B11",
    "B10",
    "B9",
    "B8",
    "B7",
    "B6",
    "B5",
    "B3",
]
ring = fmpq_mpoly_ctx.get(names, "lex")
var = dict(zip(names, ring.gens()))
(a, b, L, u, w, g, v, n, t, eta, K, z, y, x) = ring.gens()[:14]
one = ring.constant(1)
B = {i: var["B" + str(i)] for i in range(3, 16) if i != 4}
S = {i: var["s" + str(i)] for i in (12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0)}
S.update({16: one, 15: 0, 14: x, 13: y, 11: z})


def cv(A, B, i):
    return sum((val * B[i - j] for j, val in A.items() if i - j in B), ring.constant(0))


def product(P, Q):
    return {j: cv(P, Q, j) for j in range(max(P) + max(Q) + 1)}


def half(F):
    return F * fmpq(1, 2)


def substitute(po, **dd):
    return po.compose(*(dd.get(j, val) for j, val in var.items()))


def coeffs(pol, index):
    out = [{} for _ in range(pol.degrees()[index] + 1)]
    for m, c in pol.to_dict().items():
        out[m[index]][m[:index] + (0,) + m[index + 1 :]] = c
    return list(map(ring.from_dict, out))


e = {4: one, 2: a, 1: b, 0: L}
E = product(e, e)
W = {
    8: one,
    6: x - 2 * a,
    5: y - 2 * b,
    3: z - 2 * a * y - 2 * b * x + 6 * a * b,
    0: eta,
}
V = {6: u, 5: w, 4: g, 2: v, 1: n, 0: t}
for i in (12, 10, 9):
    W[i - 8] = S[i] - cv(E, W, i) - 2 * cv(e, V, i)
h = V[3] = half(S[7] - cv(E, W, 7) - 2 * cv(e, V, 7) - B[15])
k = h + B[15] - (W[6] - a) * w - (W[5] - b) * u
Q = {}
for j in range(7, -1, -1):
    Q[j] = B.get(j + 8, 0) + cv(V, V, j + 8) - cv(Q, W, j + 8)
rem = {j: B[j] + cv(V, V, j) - cv(W, Q, j) for j in (7, 6, 5, 3)}
out = {
    i: cv(E, W, i) + 2 * cv(e, V, i) + Q.get(i, 0) - K * W.get(i, 0) * fmpq(1, 4)
    for i in range(17)
}
G = w * rem[6] - u * rem[5]
J = u * rem[3] - (h + B[15]) * rem[6]
eta0 = S[8] - out[8] + eta
v0 = half(S[6] - out[6] + 2 * v)
n0 = half(S[5] - out[5] + 2 * n)


def solve65(f):
    return substitute(substitute(f, v=v0, n=n0), eta=eta0)


P = solve65(rem[7])
G0, G1, G2 = coeffs(solve65(G), 5)
s3 = solve65(out[3] - S[3])
f = -half(s3 - 2 * u * w)


def tilt(index):
    return solve65(out[index] - S[index] - (a if index == 2 else b) * (out[4] - S[4]))


def check_chart():
    for i in (16, 15, 14, 13, 12, 11, 10, 9, 7):
        assert out[i] == S[i]
    for i in (8, 6, 5):
        assert solve65(out[i]) == S[i]
    for row in (rem[7], G):
        assert all(m[6] + m[7] <= 1 and m[8] == 0 for m in row.to_dict())
    det = rem[7].derivative(6) * G.derivative(7) - rem[7].derivative(7) * G.derivative(
        6
    )
    assert det == 4 * (w**3 - 2 * u * w * g + u**2 * (h - W[5] * u + W[6] * w))
    assert J.derivative(8) == -2 * u * B[15]
    assert P.derivative(5) == 2 * k
    assert P.derivative(names.index("s6")) == w
    assert P.derivative(names.index("s5")) == u
    assert G2 == (4 * a - x) * w + (y - 4 * b) * u
    assert not any(f.degrees()[3:10])
    assert f.derivative(2) == -(k + (x - 4 * a) * w + (y - 4 * b) * u)
    assert f.derivative(2).derivative(2) == 12 * a * b - 3 * a * y - 3 * b * x + z
    for j, l in ((2, u), (1, w)):
        assert tilt(j).derivative(5) == 2 * l
        assert not any(tilt(j).degrees()[6:10])
    print("division, linear pivots, product, two tilts OK")


def sample(poly):
    # Consecutive labels in the displayed order, with formal K=0 and a=b=0.
    values = {j: ring.constant(i - 5) for i, j in enumerate(names) if i >= 11}
    return substitute(
        poly, a=ring.constant(0), b=ring.constant(0), K=ring.constant(0), **values
    )


def check_degree(index):
    l, r = (3, 4) if index == 2 else (4, 3)
    U = ring.gen(l)
    A = tilt(index).subs({5: 0})
    P0 = P.subs({5: 0})
    pp = U * P0 - k * A
    rr = 4 * U**2 * G0 - 2 * U * A * G1 + A**2 * G2
    assert all(sum(m[j] for j in (2, l, r)) <= 1 for m in k.to_dict())
    assert all(2 * m[2] + m[l] + 3 * m[r] <= 7 for m in P0.to_dict())
    for d, gg in zip((11, 7, 3), (G0, G1, G2)):
        assert all(2 * m[2] + m[l] + 3 * m[r] <= d for m in gg.to_dict())

    def clear(poly, shift, bounds):
        observed = [-1] * len(bounds)
        for m in poly.to_dict():
            i = m[l] - m[r] + shift
            assert 0 <= i < len(bounds)
            observed[i] = max(observed[i], m[2] + 2 * m[r])
        assert all(d <= e for d, e in zip(observed, bounds))
        assert poly.degrees()[r] == shift
        return sum(
            c * sample(f) ** i * U ** (shift - i)
            for i, c in enumerate(coeffs(sample(poly), r))
        )

    p = clear(pp, 3, (6, 5, 5, 4, 3, 2, 0))
    R = clear(rr, 5, (10, 9, 9, 8, 8, 7, 6, 5, 3, 2, 1))
    assert p.degrees()[l] == 6 and R.degrees()[l] == 10
    assert [pi.degrees()[2] for pi in coeffs(p, l)] == [6, 5, 5, 4, 3, 2, 0]
    ff = sample(f)
    assert ff.degrees()[2] == 2 and ff.gcd(ff.derivative(2)).is_constant()
    res = p.resultant(R, l)
    quotient, tail = divmod(res, ff**19)
    assert not tail and res.degrees()[2] == 75 and quotient.degrees()[2] == 37
    assert quotient.gcd(ff).is_constant()
    assert quotient.gcd(quotient.derivative(2)).is_constant()
    print(
        "S" + str(index),
        "sample at a=b=0: resultant 75, two base lengths 19, squarefree remainder 37",
    )


def top(pol, degree):
    # weights of a,b,L,u,w,g,v,n,t after S8,6,5 have been imposed
    weights = (-2, -3, 2, 3, 1, 4, 0, 0, 9)
    result = {}
    for m, c in pol.to_dict().items():
        assert not (m[6] or m[7] or m[9])
        wt = sum(i * j for i, j in zip(m, weights))
        assert wt <= degree
        if wt == degree:
            result[m] = c
    return ring.from_dict(result)


def check_end():
    assert top(k, 3) == -y * u
    assert top(s3, 4) == 2 * u * w - z * L**2
    assert top(P, 7) == y * u * (3 * L**2 - 2 * g)
    assert top(solve65(G), 11) == y * u * (g**2 - 3 * L**2 * g + 4 * L * u**2)
    assert (
        top(solve65(J), 12)
        == u**2 * y * (3 * L**3 + 4 * L * g - 2 * u**2) - 2 * u * B[15] * t
    )
    assert top(solve65(out[2]), 7) == 2 * u * g + 2 * a * t
    assert top(solve65(out[1]), 6) == y * (L**3 - u**2) + 2 * b * t
    assert top(solve65(out[4]), 9) == 2 * t
    assert top(k * solve65(out[0]) - 2 * w * solve65(rem[6]), 14) == -2 * y * u * L * t
    d = 2 * u * w
    D6 = W[6] * d + k * u
    D5 = W[5] * d + k * w
    D3 = W[3] * d + k * (h + B[15])

    def pivot(r, s):
        return (D3 * d - D6 * s - D5 * r + 2 * r * s) // (u * w)

    hL = pivot(a * d, b * d)
    hp = pivot((x - a) * d - D6, (y - b) * d - D5)
    T = 12 * a * b - 3 * a * y - 3 * b * x + z
    assert hL.derivative(2).derivative(2) == 4 * T**2
    assert hp.derivative(2).derivative(2) == 12 * T**2
    assert top(hL, 5) == 2 * z * L * u * y
    assert top(hp, 6) == 2 * u**2 * y**2
    print("weighted limit, both original gates, S4 and S0 OK")


if __name__ == "__main__":
    assert __debug__
    check_chart()
    check_end()
    for i in (2, 1):
        check_degree(i)
