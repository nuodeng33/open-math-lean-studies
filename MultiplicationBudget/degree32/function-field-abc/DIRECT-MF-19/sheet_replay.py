"""Exact ellipse-boundary checks for SHEET-DEGREE.

Compute winding numbers by signed Euclidean remainders in Q[t].
No root approximation or limiting argument is used in these finite checks.
The passage from finite boundaries to the degree at infinity is in the proof.
"""

from itertools import pairwise

from common_projection import make_rows
from flint import fmpq as Rat
from flint import fmpq_poly as Poly


def sign(x):
    return int(x > 0) - int(x < 0)


def winding(P, Q):
    """Traverse the rational circle chart t=-infinity to +infinity.

    A horizontal-axis crossing contributes sign(P Q') to twice the winding.
    The Cauchy index of P/Q sums precisely these signs.
    """
    if Q.degree() != 14:
        Q = Q + P  # orientation-preserving shear avoids a pole at infinity
    assert Q.degree() == 14
    assert Q.gcd(P).degree() == 0
    assert Q.gcd(Q.derivative()).degree() == 0
    chain = [Q, P % Q]
    while chain[-1].degree() > 0:
        rem = -(chain[-2] % chain[-1])
        assert rem
        chain.append(rem / abs(rem.leading_coefficient()))

    def variations(side):
        signs = [sign(h.leading_coefficient()) * side ** h.degree() for h in chain]
        return sum(a != b for a, b in pairwise(signs))

    idx = variations(-1) - variations(1)
    assert idx % 2 == 0
    return idx // 2


def specialize(rows, p, beta, c):
    f, D, A, N, P5, P3, _, _, _ = rows
    b = c * beta
    v = [Rat(0)] * 46
    v[0] = Rat(1)  # K=1
    v[5] = b
    v[14], v[16] = Rat(17), Rat(37)  # S7, S9
    v[21], v[20] = p, beta + 4 * b  # a=0
    v[18] = Rat(3, 5) * p * beta + 3 * b * p
    f2 = Rat(3, 10) * p * beta
    assert abs(f2) == 1
    # B15 and B11 are free for these checks. Arrange f=f2*(L^2+1).
    v[34] = 2 * f.derivative(3)(*v)
    v[30] = 2 * (f(*v) - f2)
    assert not f.derivative(3)(*v)
    assert f(*v) == f2 and f.derivative(3).derivative(3)(*v) == 2 * f2
    assert f.derivative(3)(*v) ** 2 - 4 * f2 * f(*v) == -4
    fixed = {i: a for i, a in enumerate(v) if i not in (1, 2, 3, 4, 42)}
    d, g, h = (row.subs(fixed) for row in (D, A, N))

    def clear(row):
        row = row.subs(fixed)
        assert not row.derivative(42).derivative(4)
        assert not row.derivative(42).derivative(42)
        assert not row.derivative(4).derivative(4).derivative(4)
        result = (
            row.subs({4: 0, 42: 0}) * d**2
            + row.derivative(4).subs({4: 0, 42: 0}) * d * g
            + row.derivative(42).subs({4: 0, 42: 0}) * d * h
            + row.derivative(4).derivative(4) * g**2 / 2
        )
        assert all(sum(m) == sum(m[1:4]) <= 7 for m in result.monoms())
        return {m[1:4]: a for m, a in result.to_dict().items()}

    return clear(P5), clear(P3), f2


def predicted(P, Q, f2, omega):
    """Extract each corner directly from the specialized affine equations."""

    def corner(row, side):
        def get(i, j, k):
            index = (i, j, k) if side == 0 else (j, i, k)
            return row.get(index, Rat(0))

        m = 4 - side
        a = sum(get(7 - m + j, j, m - 2 * j) * f2**j for j in range(m // 2 + 1))
        return a, get(5, 0, 1), get(5, 0, 0)

    det = []
    for side in (0, 1):
        a1, b1, c1 = corner(P, side)
        a2, b2, c2 = corner(Q, side)
        ab, cb = sign(a1 * b2 - a2 * b1), sign(c1 * b2 - c2 * b1)
        assert ab and cb
        det.append((ab, cb))
    # SHEET-DEGREE (2), with n=3 sign(p beta) and sign(p beta)=f2.
    twice = omega * 3 * sign(f2) + det[0][1] - det[0][0] - det[1][1]
    assert twice % 2 == 0
    return twice // 2


def measured(P, Q, f2, omega, R):
    # Put A=(R+1/R)/2, B=(R-1/R)/2. The ellipse is
    # U=omega*(A+B cos theta), W=omega*f2*(A-B cos theta), L=B sin theta.
    # With t=tan(theta/2), clear z=1+t^2. At theta=0 the tangent
    # in xi=L/U has sign omega on the edge closest to s=1/U=0.
    # Hence theta increasing is positive in (xi,s) on both sheets.
    U = Poly([R, 0, 1 / R]) * omega
    W = Poly([1 / R, 0, R]) * omega * f2
    L = Poly([0, R - 1 / R])
    z = Poly([1, 0, 1])
    assert U * W == f2 * (L**2 + z**2)

    def curve(row):
        return sum(
            a * U**i * W**j * L**k * z ** (7 - i - j - k)
            for (i, j, k), a in row.items()
        )

    return winding(curve(P), curve(Q))


def verify():
    rows = make_rows()
    count = 0
    print("p beta c predicted(+,-) measured at 10^16 and 10^40")
    for p in (Rat(10, 3), Rat(-10, 3)):
        for beta in (Rat(1), Rat(-1)):
            for c in (Rat(-13, 5), Rat(-5, 2)):
                P, Q, f2 = specialize(rows, p, beta, c)
                expected = tuple(predicted(P, Q, f2, om) for om in (1, -1))
                actual = []
                for power in (16, 40):
                    R = Rat(10**power)
                    pair = tuple(measured(P, Q, f2, om, R) for om in (1, -1))
                    assert pair == expected
                    actual.append(pair)
                    count += 2
                print(p, beta, c, expected, *actual)
    assert count == 32
    print(count, "finite oriented winding checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    verify()
