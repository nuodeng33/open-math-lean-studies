"""An independent check with the two actual products, with no marker or Laurent solve."""

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

X = Poly([0, 1])
band = 144
# Use the H, X^4, X^2, X basis for both means and half differences.
seed = [
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    2,
    -4,
    3,
    3,
    1,
    1,
    0,
    0,
    0,
    0,
    0,
    Q(-329, 3),
    Q(-290, 3),
    0,
    0,
    -1,
    -1,
    -1,
    0,
    1,
    -3,
    Q(5, 3),
    2,
    1,
    Q(-44, 3),
    -47,
    Q(-703, 6),
    -185,
    -153,
    Q(-1711, 18),
    0,
    Q(47, 3),
    Q(39, 2),
    Q(115, 6),
    4,
    Q(248, 3),
]
assert len(seed) == 48


def outputs(k=None):
    z = [Poly([q]) + (X**band if j == k else 0) for j, q in enumerate(seed)]

    def row(j, vs):
        return sum((z[j + i] * p for i, p in enumerate(vs)), Poly([]))

    L = X**4 + z[0] * X**2 + z[1] * X
    H = X**8 + row(2, [X**i for i in [6, 5, 4, 3, 2, 1]])
    T = H * L
    V = [T, H, X**4, X**2, X, X**0]

    def product(j, c):
        return (T + row(j, V[1:-1])) ** 2 - c * row(j + 4, V[1:-1]) ** 2

    P = product(8, 1)
    S = H + row(16, V[2:])
    Z = (P + row(20, V[:-1])) * S + row(25, V[:2])
    # Fixed readout of Section 6, invisible through drop 27.
    Z += Q(-5992, 9) * X**4 + 155 * X**2 + Q(1864, 9) * X
    A = product(27, 3)
    lam = 2 * (z[27] - z[8])
    J = A - P + lam * row(42, V)
    den = lam**2
    num = ((P + row(36, V)) * lam + z[35] * J) * J
    return Z, S, num, den


Z, S, num, den = outputs()
assert den == Poly([4])
Y = num / Q(4)
assert (Z**3 - S * Y**2).degree() <= 64


def diff(i):
    dZ, dS, dnum, dden = [Poly(p.coeffs()[band : 2 * band]) for p in outputs(i)]
    dY = (dnum - dden * Y) / 4
    geom = 3 * Z**2 * dZ - dS * Y**2 - 2 * S * Y * dY
    assert all(geom[96 - k] == 0 for k in (0, 1, 2, 3, 5))
    return (
        [geom[96 - k] for k in range(4, 28) if k != 5]
        + [dZ[i] for i in range(30, 4, -1)]
        + [dY[i] for i in range(42, 16, -1)]
    )


A = list(zip(*(diff(j) for j in range(48))))
assert len(A) == 75
for name, B in [("Z", A[23:49]), ("Y", A[49:75])]:
    fixed = B + A[:22]
    J = Mat(fixed)
    print(name, "match through 18:", J.det())
    assert (
        J.det()
        == {"Z": 837916366510639823192064, "Y": -666316616447706431530991616}[name]
    )
    M = Mat(fixed + [A[22]])
    ker = Mat(A[22:23]) * J.inv()
    print(name, "gradient of order-27 defect", ker[0, 25], "in last output slot")
    assert M.rank() == 48
    assert (
        ker[0, 25]
        == {"Z": Q(665937674001, 225801628406), "Y": Q(-782591459398, 60748335297)}[
            name
        ]
    )
    assert [k for k in range(26) if not ker[0, k]] == [22, 24]
