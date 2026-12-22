"""Exact independent checks for RESIDUE-SCALAR. No sampled prefixes or targets."""

from sympy import ZZ, Rational, cancel, symbols
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("enable assertions")


R, *gens = ring("u v w d e h4 h2 h1 f4 f2 f1 j t T n4 n6 n7 n8 n9 n10 n11 n12 n13", ZZ)
u, v, w, d, e, h4, h2, h1, f4, f2, f1, j, t, T, n4, *tail = gens
h = w - u * e - v * d + 2 * d * e
p = w - u * v + u * e + v * d - 2 * d * e
q = (u - 2 * d) * (v - 2 * e)


def ri(i):
    return i * (p + i * q)


def mul(a, b, bound):
    return [
        sum(
            (a[s] * b[r - s] for s in range(r + 1) if s < len(a) and r - s < len(b)),
            R.zero,
        )
        for r in range(bound + 1)
    ]


def series(a, b, bound):
    assert b[0] == R.one
    out = []
    for r in range(bound + 1):
        out.append(
            (a[r] if r < len(a) else R.zero)
            - sum((b[s] * out[r - s] for s in range(1, min(len(b), r + 1))), R.zero)
        )
    return out


H = [R.one, R.zero, u, v, h4, w, h2, h1, R.zero]
L = [R.one, R.zero, d, e, j]
D = mul(H, L, 12)
D[8] += f4
D[10] += f2
D[11] += f1
D[12] += t
assert h == ri(1) == series(H, L, 5)[5]
c8, c6, c5 = D[4] - u * d, D[6] - v * e, D[7] - w * d
assert d * c5 + e * c6 + c8 * (w - d * v - e * u) - D[9] == h * h4
assert c8 - h4 == j
assert c6 - d * h4 - j * u == h2
assert c5 - e * h4 - j * v == h1
assert series(mul(H, H, 5), D, 5)[5] == h
inv = series([R.one], H, 4)
assert inv == [R.one, R.zero, -u, -v, u**2 - h4]


# Recover the leading power of j from a two-variable expansion independent
# of the formula in the manuscript. Write z=1/X, x=j*z^4 and t=j^3*T.
# Rows of the reversed denominator then form a polynomial in x with
# coefficients in z. Only z^0..z^5 are needed. The x^3 term is T.
def compressed(N, k, phi):
    H0 = H[:6]
    L0 = [R.one, R.zero, d, e]
    D0 = mul(H0, L0, 5)
    N0 = mul(N, L0, 5) if phi else N[:6]
    N1 = N[:6] if phi else [R.zero] * 6
    top = 3 * k - (1 if phi else 2)
    vals = []
    for r in range(top + 2):
        rhs = list(N0 if r == 0 else N1 if r == 1 else [R.zero] * 6)
        if r >= 1:
            tmp = mul(H0, vals[-1], 5)
            rhs = [a - b for a, b in zip(rhs, tmp)]
        if r >= 3:
            rhs = [a - T * b for a, b in zip(rhs, vals[-3])]
        vals.append(series(rhs, D0, 5))
    # The only higher possible j-degree would require defect one.
    assert vals[top + 1][1] == R.zero
    return vals[top][5]


for k in (3, 4):
    A = (k + 1) * u + k * d
    B = (k + 1) * v + k * e
    C = (k + 1) * (w - u * v) - k * d * e
    N = [R.one, R.zero, A, B, n4, C + A * B] + tail
    assert (k + 1) * p == C + A * e + B * d - (3 * k + 2) * d * e
    assert (k + 1) ** 2 * q == (A - (3 * k + 2) * d) * (B - (3 * k + 2) * e)
    # Exact t^(k-1) coefficient before scaling. By the geometric series
    # this is (-1)^(k-1)[z^13] N L/(D-t)^k in reversed variables.
    bar = list(D)
    bar[12] -= t
    coeff = mul(N, L, 13)
    for _ in range(k):
        coeff = series(coeff, bar, 13)
    g = (-1) ** (k - 1) * coeff[13]
    assert series(coeff, bar, 1)[1] == R.zero
    assert g.diff(j).diff(j) == (-1) ** (k - 1) * k * (k - 1) * h
    assert all(g.diff(f) == R.zero for f in (f4, f2, f1))

    phi = compressed(N, k, True)
    high = compressed(N, k, False)
    if k == 3:
        assert phi == T * (ri(2) + 3 * h * T)
        assert high == -(ri(3) + 5 * ri(2) * T + 3 * h * T**2)
    else:
        assert phi == -T * (ri(3) + 6 * ri(2) * T + 6 * h * T**2)
        assert high == ri(4) + 8 * ri(3) * T + 15 * ri(2) * T**2 + 4 * h * T**3
    print("k", k, "leading powers", 3 * k - 1, 3 * k - 2, "highest t terms OK")


# Independent sign checks at the nonzero limiting branches.
a, z, x = symbols("a z x")


def norm(i):
    return i * (1 + (i - 1) * a)


F = norm(3) + 6 * norm(2) * z + 6 * z**2
J = norm(4) + 8 * norm(3) * z + 15 * norm(2) * z**2 + 4 * z**3
assert cancel(2 * F.subs(z, -Rational(1, 2)) + 3) == 0
a0 = -(1 + 4 * z + 2 * z**2) / (2 + 4 * z)
top = 22 * z**4 + 44 * z**3 + 45 * z**2 + 16 * z + 2
assert cancel(F.subs(a, a0)) == 0
assert cancel(J.subs(a, a0) + top / (2 * z + 1)) == 0
assert (
    cancel(
        128 * top.subs(z, x - Rational(1, 4))
        - 2816 * x**2 * (x + Rational(1, 2)) ** 2
        - 1888 * x**2
        - 48 * x
        - 27
    ).expand()
    == 0
)
assert 48**2 < 4 * 1888 * 27
K = -(norm(3) + 5 * norm(2) * z + 3 * z**2)
assert cancel(3 * K.subs(z, -norm(2) / 3) - (16 * a**2 + 14 * a + 7)) == 0
assert 14**2 < 4 * 16 * 7
print("signs OK")
