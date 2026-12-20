"""Transversality of the finite-P, unbounded-alpha chart over Y15."""

from b_fifteen_orient import X, jac, order, seed


def poly(vals, degs):
    return sum(c * X**i for c, i in zip(vals, degs))


def alpha0(z):
    zz = z
    A, B, C, H, E, J, k, ell, W0, L1, L2, L4, b, L0 = zz[:14]
    chi = A * ell + B * k - 2 * k * ell
    V = X**8 + A * X**6 + B * X**5 + C * X**4 + chi * X**3 + H * X**2 + J * X + E
    F, G = -(A - 2 * k) * b, -(B - 2 * ell) * b
    W = X**4 + k * X**2 + ell * X + W0
    T = (
        W * V
        + F * X**6
        + G * X**5
        + L4 * X**4
        + (k * G + ell * F) * X**3
        + L2 * X**2
        + L1 * X
        + L0
    )
    P = poly(zz[14:25], range(11)) + 2 * (A - 2 * k) * (B - 2 * ell) * b * X**11
    R = zz[25] * V + poly(zz[26:], [4, 2, 1, 0])
    return V * T**2 + T * P + R


if __name__ == "__main__":
    i = 0
    y = seed(i)
    J = jac(lambda z: [alpha0(z)[j] for j in order if j != 15], y)
    assert int(J) % 65521 == 44737
    print(i, J, int(J) % 65521)
