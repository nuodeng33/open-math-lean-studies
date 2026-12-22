"""Independent audit of collective DEFECT projections.

No repository module imports.  Use drop, signed s power as separate indices,
the square root S = sqrt(P^2+4bZ), Q=(P+S)/2, C=Z/Q, J=S/C,
and the operand F=Q+[(J-b)Delta]_++x^2.  All arithmetic QQ-polynomial.
"""

from sympy.polys.domains import QQ
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("enable assertions")

R, *vv = ring(
    "U V h d e H4 H2 H1 j theta delta tau a b i l r m n alpha f4 f2 f1 t p q E0 E2 E3 E4 X Y Z0",
    QQ,
)
(
    U,
    V,
    h,
    d,
    e,
    H4,
    H2,
    H1,
    j,
    theta,
    delta,
    tau,
    a,
    b,
    i,
    l,
    r,
    m,
    n,
    alpha,
    f4,
    f2,
    f1,
    t,
    p,
    q,
    E0,
    E2,
    E3,
    E4,
    X,
    Y,
    Z0,
) = vv
K = 2 * U * V
u, v = U + 2 * d, V + 2 * e
w = h + e * U + d * V + 2 * d * e


# Format {drop: {exponent of s: coefficient}} with no negative weights.
def mix(*args):
    out = {}
    for block in args:
        for i, row in block.items():
            if i > 44:
                continue
            dest = out.setdefault(i, {})
            for j, y in row.items():
                if i - 4 * j > 13:
                    continue
                assert i >= 4 * j
                dest[j] = dest.get(j, R.zero) + y
    return {
        i: {j: y for j, y in row.items() if y}
        for i, row in out.items()
        if any(row.values())
    }


def times(A, B, target=-1):
    out = {}
    for i, row in A.items():
        for k, row2 in B.items():
            index = i + k
            if index > 44 or (target >= 0 and index != target):
                continue
            for j, x in row.items():
                for l, y in row2.items():
                    power = j + l
                    if index - 4 * power > 13:
                        continue
                    dest = out.setdefault(index, {})
                    dest[power] = dest.get(power, R.zero) + x * y
    return mix(out)


def act(A, c=1, shift=0, power=0):
    return mix(
        {k + shift: {j + power: c * y for j, y in row.items()} for k, row in A.items()}
    )


def poly(**kwargs):
    return mix({int(k): {0: R(z)} for k, z in kwargs.items()})


def part(A, deg):
    return {i: x for i, x in A.items() if i <= deg}


def get(A, i, s):
    return A.get(i, {}).get(s, R.zero)


def divide(A, B, n):
    Q = {}
    for i in range(n + 1):
        top = mix({i: A.get(i, {})}, act(times(Q, B, i), -1))
        if i in top:
            Q[i] = top[i]
    return Q


H = poly(**{"0": 1, "2": u, "3": v, "4": H4, "5": w, "6": H2, "7": H1})
L = poly(**{"0": 1, "2": d, "3": e})
T = times(H, L)
D = mix(T, act(H, j, 4), poly(**{"8": f4, "10": f2, "11": f1, "12": t}))
psi = poly(**{"0": 1, "2": U + d, "3": V + e})


def data(base):
    if base:
        x1, x2 = alpha * U, -alpha * V
        m1, m2 = 2 * x1, 2 * x2
        cstar, qa, th = R.zero, R.zero, 3 * tau
        xx, yy, zz = X, R.zero, -X
    else:
        x1, x2, m1, m2 = i, l, m, n
        cstar, qa, th = r, a, theta
        xx, yy, zz = X, Y, Z0
    Sn = mix(H, act(L, cstar, 4), poly(**{"6": m1, "7": m2}))
    E = mix(
        Sn,
        act(psi, th, 4),
        poly(
            **{
                "8": E0,
                "9": th * h,
                "10": E2,
                "11": E3,
                "12": E4,
                "13": h * delta - j * h * th - d * E3 - e * E2,
            }
        ),
    )
    Z = times(times(D, D), times(D, E))
    A = mix(H, act(L, qa, 4), poly(**{"6": x1, "7": x2}))
    B = mix(act(H, tau), act(L, b, 4), poly(**{"6": p, "7": q}))
    P = times(mix(D, act(A, 1, 4, 1)), mix(D, act(B, 1, 4)))
    dt = delta - 2 * th * tau + 3 * tau**2
    beta = {4: {1: -R.one, 0: th - 2 * tau, -1: dt, -2: (2 * th - 5 * tau) * dt}}
    rad = mix(times(P, P), act(times(beta, Z), 4))
    S = {0: {0: R.one}}
    for k in range(1, 30):
        new = act(mix({k: rad.get(k, {})}, act(times(S, S, k), -1)), R(QQ(1, 2)))
        if k in new:
            S[k] = new[k]
    Q = act(mix(P, S), R(QQ(1, 2)))
    C = divide(Z, Q, 29)
    J = divide(S, C, 17)
    delta_poly = mix(act(Sn, xx, 12, 3), act(psi, yy, 16, 3), {20: {5: zz}})
    G = mix(part(C, 20), act(delta_poly, -1))
    Delta = mix(C, act(G, -1))
    F = mix(
        part(Q, 24), part(times(mix(J, act(beta, -1)), Delta), 24), {24: {6: xx**2}}
    )
    error = mix(Z, act(times(F, G), -1))
    for piv, gen in [(32, T), (36, H)]:
        error = mix(error, act(times({piv: error[piv]}, gen), -1))
    return error, C, times(J, Delta)


err, C, M = data(False)
z1, z2 = m - i, n - l
j2, j3 = r * U - m, r * V - n
hy = h * (r - a) + V * z1 + U * z2


def E(j, s):
    return get(err, 44 - j, s)


for row, order in [(11, 6), (10, 7), (9, 7), (7, 7), (6, 8), (5, 8), (3, 8)]:
    assert max(err.get(44 - row, {0: 0})) <= order
for row, z0 in [(10, z1), (9, z2), (7, v * z1 + u * z2)]:
    assert E(row, 7) == -(3 * X**2 + 2 * Z0) * z0
for row, za, j0 in [(6, z1, j2), (5, z2, j3)]:
    assert E(row, 8) == -(X**2 + 2 * Z0) * za - X * Z0 * j0
assert E(3, 8) == e * E(6, 8) + d * E(5, 8) - (X**2 + 2 * Z0) * (
    V * z1 + U * z2
) - X * Z0 * h * r - 2 * Z0 * (Y * h - hy)


def M0(index, s):
    return get(M, 24 + index, s)


assert (
    E(3, 8)
    - (v - e) * E(6, 8)
    - (u - d) * E(5, 8)
    + X * (M0(5, 5) + e * M0(2, 5) + d * M0(3, 5))
    + 2 * Z0 * (Y * h - hy)
    == 0
)
assert V * E(6, 8) + U * E(5, 8) + X * (V * M0(2, 5) + U * M0(3, 5)) == -(
    3 * X**2 + 2 * Z0
) * (V * z1 + U * z2)
print("General leading coefficients and both elimination identities pass.")

err, C, M = data(True)
z1, z2 = alpha * U, -alpha * V


def gamma(i):
    return get(C, 20 - i, 1) - z1 * get(H, 10 - i, 0) - z2 * get(H, 9 - i, 0)


g1 = gamma(6) - u * gamma(8)
g2 = gamma(5) - v * gamma(8)
g3 = gamma(3) - w * gamma(8) - e * g1 - d * g2
e1 = K * b - V * (p + g1) - U * (q + g2)
e3 = h * b + 2 * z1 * z2 - g3
A = V * M0(2, 4) + U * M0(3, 4)
B = M0(5, 4) + (V + e) * M0(2, 4) + (U + d) * M0(3, 4)
# DzN=K X (l.z)' from the two square and two Laurent constraints.
DzN = K * B - K * X * e3 + h * (X * e1 - A)
Lam = 3 * X**2 - 2 * X
L3 = (
    E(3, 7)
    - (v - e) * E(6, 7)
    - (u - d) * E(5, 7)
    + X * (M0(5, 4) + e * M0(2, 4) + d * M0(3, 4))
    + 2 * X * get(C, 21, 2)
)
L7 = E(7, 6) - v * E(10, 6) - u * E(9, 6)
lo = K * X * (V * E(6, 7) + U * E(5, 7) + X * A) - Lam * DzN
hi = K * X * (V * E(10, 6) + U * E(9, 6)) - Lam * DzN
n3 = K * X * 14 * L3 + 9 * lo
n7 = K * X * 7 * L7 + 2 * hi
for expression in (L3, L7, lo, hi, n3, n7):
    for arg in [b, f1, f2, f4, t, E0, E4]:
        assert expression.diff(arg) == 0
for expr, expected in [
    (lo, -Lam * X * h),
    (hi, -(X**2) * (3 * X * h - 2 * h - K * X)),
    (n3, -9 * Lam * X * h),
    (n7, -2 * X**2 * (3 * X * h - 2 * h - K * X)),
]:
    assert expr.diff(E3) == U * expected
    assert expr.diff(E2) == V * expected
    assert expr.diff(q) == -3 * U * expected
    assert expr.diff(p) == -3 * V * expected
assert L3.evaluate(X, QQ(2, 3)) == ((32 * z1 * z2) / R(3)).evaluate(X, QQ(2, 3))
assert L7.evaluate(X, QQ(2, 3)) == ((14 * z1 * z2) / R(3)).evaluate(X, QQ(2, 3))
assert lo.evaluate(X, QQ(2, 3)) == 0
print(
    "Projected residual jets, both remote divisor limits and both transverse constants pass."
)
