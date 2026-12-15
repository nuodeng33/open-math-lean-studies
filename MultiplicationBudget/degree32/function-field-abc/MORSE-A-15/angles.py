"""High stationary points in the large angle limit. Run with python -B angles.py."""

from math import prod

from audit import (
    a,
    acb,
    acb_mat,
    arb,
    b,
    ctx,
    ev,
    g,
    l,
    one,
    pol,
    product,
    sg,
    uni,
    zero,
)


def angle(A, B):
    # S=X^16, quartic coefficients A,B.
    # In this script (g,l,b,a) represent the scaled (g,lambda,w,u).
    u, w = a, b
    B = one * B
    ee = [zero, B, A * one, zero, one]
    S = [zero] * 16 + [one]
    D = pol(S, ee)
    Z = pol(S, product(ee, ee))
    z = [r for r in D]
    for i in range(9):
        z[i] -= l * Z[i]
    z[6] += u
    z[5] += w
    z[4] = g
    for i in [3, 2, 1, 0]:
        z[i] = zero
        z[i] = -product(z, z)[i + 12] / 2
    r = product(z, z)
    F, E, J, Y = [r[i] for i in [11, 10, 9, 7]]
    Y -= 2 * B * E + 2 * A * J
    assert F.derivative(2) == 2 * u and E.derivative(0) == 2 * u
    assert J.derivative(0) == 2 * w
    Dcol = z[3] - D[3] + l * Z[3] - (0 - 3 * B) * u - (0 - 3 * A) * w
    return F, E, J, Y, Dcol


def eliminate_angle(A, B):
    F, E, J, Y, _d = angle(A, B)
    u = a
    W0 = -F.subs({2: 0})

    def sub(r):
        h = r.degrees()[2]
        x = sum(
            q * (2 * u) ** (h - e[2]) * g ** e[0] * W0 ** e[2] * l ** e[1] * u ** e[3]
            for e, q in r.terms()
        )
        return x

    def drop(x):
        while not x % u:
            x = x // u
        return x

    P = drop(sub(E).resultant(sub(J), 0))
    Q = drop(sub(E).resultant(sub(Y), 0))
    R = P.resultant(Q, 1)
    rr = uni(R)
    return P, Q, rr, W0


def test(A, B):
    E0, E1, E2, E3, d = angle(A, B)
    P, V, R, w0 = eliminate_angle(A, B)
    x = R.right_shift(16)
    assert (
        R == x.left_shift(16)
        and x.degree() == 22
        and x[0]
        and x.gcd(x.derivative()).degree() == 0
    )
    disc = w0.derivative(1).subs({1: 0}) ** 2 - 2 * w0.derivative(1).derivative(
        1
    ) * w0.subs({1: 0})
    rows = [E0, E1, E2, E3]

    def f(h, z):
        return sum(y * prod(z[k] ** e[k] for k in range(4)) for e, y in h.terms())

    def jac(z):
        return acb_mat([[f(h.derivative(k), z) for k in range(4)] for h in rows])

    def vals(z):
        return acb_mat([[f(h, z)] for h in rows])

    I = acb_mat([[int(i == j) for i in range(4)] for j in range(4)])
    pairs = []
    Us = []
    for u, m in x.complex_roots():
        real = u.imag == 0
        assert m == 1 and (real or not u.imag.contains(0))
        roots = ev(P, [0, 0, u], 1).roots(tol=1e-48, maxprec=ctx.prec)
        test = ev(V, [0, 0, u], 1)
        s = min(roots, key=lambda y: abs(test(y)).mid())
        v = ev(w0, [s, 0, u]) / (2 * u)
        gg = -ev(E1.subs({0: 0}), [s, v, u]) / (2 * u)
        z = [acb(t.real.mid()) if real else t.mid() for t in [gg, s, v, u]]
        for _ in range(2):
            dz = jac(z).solve(vals(z))
            z = [(z[i] - dz[i, 0]).mid() for i in range(4)]
        r = arb(0, 2**-96)
        delta = acb(r, r)
        box = [v0 + delta for v0 in z]
        assert all(not old.overlaps(box[3]) for old in Us)
        Us.append(box[3])
        J = jac(box)
        assert not J.det().contains(0)
        inv = jac(z).inv().mid()
        bound = -inv * vals(z) + (I - inv * J) * acb_mat([[delta]] * 4)
        assert all(delta.contains_interior(v0) for v0 in bound.entries())
        assert not (box[3] * box[2] * f(d, box)).contains(0)
        if real:
            assert all(v0.imag == 0 for v0 in z)
            # Reversal of four columns is even.
            signs = sg((box[3] * box[2]).real), sg(J.det().real)
            pairs.append(signs)
        else:
            assert not box[3].imag.contains(0)
    assert len(Us) == 22
    table = [pairs.count((s, h)) for s in (-1, 1) for h in (-1, 1)]
    nu = sum(s * h for s, h in pairs)
    Hess = -sum(h for s, h in pairs)
    print(
        "angle, disc, real, signs, nu, Hessian", A, B, disc, len(pairs), table, nu, Hess
    )
    if abs(B) == 4:
        assert len(pairs) == 8 and nu == 2 * sg(B) and Hess == 2
    else:
        assert len(pairs) == 10 and nu == 0 and Hess == 4


if __name__ == "__main__":
    ctx.prec = 512
    for B in [4, -4, 5, -5]:
        test(-1, B)
