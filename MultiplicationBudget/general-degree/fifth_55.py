"""Exact row and escape checks for FIFTH-55.md. Run with assertions."""

if not __debug__:
    raise RuntimeError("enable assertions")

import sympy as s

X, t, h, w, a, b, c, d, r, u, v, l, y, z = s.symbols("X t h w a b c d r u v l y z")
D = d + r * t
B = w * b + l * t
Q = X**4 + t * X**3
U = X**7 + c * X**5 + d * X**3 + r * Q + u * X**2 + (v + w * y) * X
Z = w * (X**6 + a * X**5 + b * X**3) + l * Q + y * X**2 + z * X
P = s.Poly(s.expand(U**2 - Z**2), X)
assert [P.nth(14), P.nth(13)] == [1, 0]
for idx, row in enumerate(
    [
        2 * c - w**2,
        2 * r - 2 * a * w**2,
        2 * D + c**2 - a**2 * w**2 - 2 * w * l,
        2 * u + 2 * c * r - 2 * w * B - 2 * a * w * l,
        2 * v + 2 * c * D + r**2 - 2 * a * w * B - l**2,
    ],
    start=1,
):
    assert s.expand(P.nth(13 - idx) - row) == 0
HA = P.nth(5) - c * P.nth(7) - a * P.nth(6)
HB = P.nth(3) - t * P.nth(4) - d * P.nth(7) - b * P.nth(6)
ha1, ha2 = 2 * (w * r + a * l - B), 2 * (w * (c + a**2) - l)
hb1, hb2 = (
    2 * w * (u - t * D + a * d - b * c) + 2 * b * l,
    2 * (t * B + d * w + a * b * w),
)
assert s.expand(HA - HA.subs({y: 0, z: 0}) - ha1 * y - ha2 * z) == 0
assert (
    s.expand(HB - HB.subs({y: 0, z: 0}) - hb1 * y - hb2 * z - t * y**2 + 2 * y * z) == 0
)
print("All fifth-product rows and both residual equations agree identically.")


def disc(a0, a1, a2, b0, b1, b2, t):
    return (2 * a0 + a2 * b1 - a1 * b2) ** 2 - 4 * (t * a2 + 2 * a1) * (
        a2 * b0 - a0 * b2
    )


args = s.symbols("a0:3 b0:3")
a0, a1, a2, b0, b1, b2 = args
elim = s.cancel(
    a2 * (b0 + b1 * y + b2 * z + t * y**2 - 2 * y * z).subs(z, -(a0 + a1 * y) / a2)
)
assert s.expand(s.discriminant(elim, y) - disc(*args, t)) == 0

# Check the scaled limit with freely varying lower coefficients and remainders.
# In each array the (bounded) remainder occupies the *entire* indicated range
# of powers of t. In particular this is not just a fixed-slope test.
p, x, m, D0 = s.symbols("p x m D0")
hs = p**5
T = x / p


def poly(name, n):
    return sum(s.Symbol(name + str(i)) * T**i for i in range(n + 1))


data = [
    D0 + hs * poly("A", 4),
    -2 * m * T**2 + poly("B", 1) + hs * poly("C", 2),
    -2 * m * T + poly("E", 0) + hs * poly("F", 1),
    hs * poly("G", 1) + hs**2 * poly("H", 5),
    hs * poly("I", 2),
    hs * (2 * m * T**3 + poly("J", 2) + hs * poly("K", 3)),
]
scaled = s.Poly(s.expand(disc(*data, T)), p, x)
assert scaled.degree(x) == 10
lim = 4 * (D0**2 - 8 * D0 * m**2 * x**5 + 4 * m**4 * x**10)
assert s.expand(scaled.as_expr().subs(p, 0) - lim) == 0
assert s.discriminant(lim, x) != 0
for sign in (-1, 1):
    assert s.expand(lim.subs(x**5, D0 * (1 + sign * s.sqrt(3) / 2) / m**2)) == 0
print("Degree 10. Scaled limit, absence of poles and both real endpoints verified.")


def fifth_check(n):
    # One exact family, independently using the original factors and Gaussian
    # elimination. T0=R+h^2*(X^5-X^4), C0=A+h*X^5, A=X^6.
    # Here R4=1, d*=1 and mu=1/sqrt(2).
    R = X**7 + X**4
    HH = s.Poly(R**2 + X**6, X)
    h0 = s.Rational(n, 10**10)
    TT = R + h0**2 * (X**5 - X**4)
    CC = X**6 + h0 * X**5
    # Rational w via the chart Z/w and scaled variables Y=w*y,Z1=w*z.
    kk = 2 * h0**2
    rr = HH.nth(11) / 2 + h0 * kk
    dd = (rr - 1 + h0**2) * t
    ll = (2 * dd + h0**4 - h0**2 * kk - HH.nth(10)) / 2
    uu = HH.nth(9) / 2 - h0**2 * rr + ll * (t + h0)
    vv = HH.nth(8) / 2 - h0**2 * dd - rr**2 / 2 + h0 * ll * t + ll**2 / (2 * kk)
    mean = TT + (rr - 1 + h0**2) * Q + uu * X**2 + (vv + y) * X
    diff = kk * CC + ll * Q + y * X**2 + z * X
    rem = s.Poly(s.expand(mean**2 - diff**2 / kk - HH.as_expr()), X)
    assert rem.degree() <= 7
    for base in (TT, CC, Q):
        pp = s.Poly(base, X)
        rem = rem - pp * rem.nth(pp.degree())
    A, B = rem.nth(5), rem.nth(3)
    Az = A.coeff(z)
    assert s.degree(Az, t) == 1 and s.gcd(Az, A.coeff(y)) == 1
    q = s.cancel(Az * B.subs(z, -A.subs(z, 0) / Az))
    dis = s.Poly(s.discriminant(q, y), t)
    assert dis.degree() == 10 and dis.LC() > 0
    assert s.gcd(dis, s.Poly(q, y).LC()) == 1
    assert dis.gcd(dis.diff()).degree() == 0
    assert dis.count_roots() == 2
    assert dis.count_roots(0, s.oo) == (2 if n == 1 else 0)
    print(f"Exact family h={h0}: two simple real zeros on the required half-line.")


for n in (1, -1):
    fifth_check(n)
