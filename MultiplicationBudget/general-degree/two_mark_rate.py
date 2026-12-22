"""Exact sharpness test for FIXED-FACTOR-ESCAPE.md.  No sampling or root solve."""

from sympy import Poly, Rational, cancel, expand, fraction, limit, rem, symbols

if not __debug__:
    raise RuntimeError("enable assertions")

eps = Rational(1, 128)
x, y, t, u, X = symbols("x y t u X")

# At the unperturbed point the two planar lines have a unique intersection.
Rx, Ry = (eps**2 / (1 + s**2) for s in (x, y))
tx, ty = (eps * (s - 1) * (x + y) / ((1 + x**2) * (1 + y**2)) for s in (y, x))
assert cancel(eps * (tx - ty) - (Rx - Ry)) == 0
assert cancel(eps * (x * tx - y * ty) - (Rx - Ry)) == 0
assert cancel((tx - ty) / (x - y) + eps * (x + y) / ((1 + x**2) * (1 + y**2))) == 0
assert 6 * eps**2 < Rational(1, 2)
print("Forbidden base intersection and uniform smallness verified.")

# On the real branch t=1/x and y=2x.  The scalar u denotes x*t_x.
Rx = eps**2 * t**2 / (1 + t**2)
Ry = eps**2 * t**2 / (4 + t**2)
diff = Rx - Ry
u2 = (1 + 2 * t * diff) / (1 + t**2)
assert limit(u2, t, 0) == 1
c = (t * (eps * t * u - diff), t * (eps * u - diff))
z = (4 * c[0] / t - 2 / t, 4 * c[1] / t - 2 / t, 2 * Ry - 2 / t)
z0 = (1 - 2 * c[0], 1 - 2 * c[1], 1)


def zero(expr):
    num, den = fraction(cancel(expr))
    assert u not in den.free_symbols
    assert rem(num, u**2 - u2, u) == 0


def atzero(expr):
    return limit(cancel(expr).subs(u, 1), t, 0)


for ell, rho in [(t, u), (t / 2, 0)]:
    p = 1 + ell**2
    b1, b2 = eps * ell**2, eps * ell
    zero(z0[0] + ell * z[0] - 2 * rho * b1 + rho**2 * p)
    zero(z0[1] + ell * z[1] - 2 * rho * b2 + rho**2 * p)
    zero(z0[2] + ell * z[2] - 2 * b1 * b2 / p + rho**2 * p)
assert [atzero(w / t) for w in c] == [0, eps]
assert [atzero(t * w) for w in z] == [-2, -2, -2]
print("All low square identities at the two exact positions verified.")

# Check the same identities in the original products by clearing A^2=p.
H = X**8 + X**6 + X**5 + X**3
L = X**4
T = H * L
R = H + eps * X**2
low = (L * X**2, L * X, X**3)
dot = lambda a: sum(c * w for c, w in zip(a, low))
F0 = T**2 - (H**2 + sum(low)) / 4
F = F0 + (c[0] * low[0] + c[1] * low[1]) / 2
G = T * R - eps * H * X / 2 - dot(z) / 4
for ell, rho in [(t, u), (t / 2, 0)]:
    p = 1 + ell**2
    N = p * (H + rho * L) + eps * ell**2 * X**2 + eps * ell * X
    # Difference of the two shifts is N/sqrt(p).
    error = Poly(expand(p * ((2 * T + ell * R) ** 2 - 4 * (F + ell * G)) - N**2), X)
    for direction in (T, H, X**4, X**2, X, 1):
        direction = Poly(direction, X)
        error = error - direction * error.nth(direction.degree())
    for value in error.all_coeffs():
        zero(value)
print("Original marks are equal modulo V.")

product = Poly(expand(F * G), X)
assert [atzero(t * product.nth(j)) for j in (30, 29, 27)] == [
    Rational(1, 2),
    Rational(1, 2),
    Rational(5, 2),
]
print("Exact limits t*z=(-2,-2,-2), t*(FG)_(30,29,27)=(1,1,5)/2, delta/|t|=1/256.")
