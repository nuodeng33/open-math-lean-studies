"""Check finite identities used in the neutral and zero-slope arguments."""
from fractions import Fraction as Q
import sympy as sp
from verify_o8_bounded_offsets import data, dot, n2, add, mul


def check_grads():
    P, Y, U = (1, 0, 4), (1, 4, 3), (16, -1, -4)
    J = [(x, y) for x, y in data(4) if dot(x, U) > 0]
    assert all(x[2] < 4 for x, _ in J)
    h = tuple(sum(x[i]*y for x, y in J) for i in range(3))
    V = tuple(sum(x[i]*dot(x, U) for x, y in J) for i in range(3))
    assert h == (1, -12, 7) and V == (72, 124, 114)
    a = sp.Symbol("a")
    k0 = mul(-1, add(h, mul(a, P)))
    k1 = add(k0, Y)
    assert sp.expand(n2(k1)-n2(k0)) == 26*(3-a)
    assert sp.expand(dot(k0, k1)) == 17*a**2 + 45*a + 220
    assert sp.expand(dot(Y, k0)) == 26-13*a and sp.expand(dot(Y, k1)) == 52-13*a
    g0 = add(h, mul(2, P))
    assert dot(Y, g0) == 0
    g0 = add(h, mul(4, P))
    g1 = add(g0, mul(-1, Y))
    assert dot(Y, g1) == 0 and dot(g0, g1) == n2(g1) == 672
    k0 = mul(-1, add(h, mul(3, P)))
    k1 = add(k0, Y)
    ell = lambda k: add(k, mul(-Q(n2(k), dot(k, Y)), Y))
    assert n2(k0) == n2(k1) == 521 and dot(k0, k1) == 508
    assert [dot(g, V) for g in (k0, k1, ell(k0), ell(k1))] == [-966, -56, 35504, -36526]
    assert all(dot(ell(k), k) == dot(ell(k), U) == 0 for k in (k0, k1))
    assert dot(ell(k0), k1) > 0
    print("strict set, both zero slopes, equal-norm projections passed")


def check_pair():
    # Retain terms through order two in A,w. Here d=o(A), assigned
    # degree two only to discard d times another vanishing quantity.
    t, A, d, k, eta, v, g, gb, cp = sp.symbols("t A d k eta v g gb cp")
    C = t*A-t**2*d
    # v=V.w, g=k_i.V, gb=bar_k.V, cp=eta^2 bar_k.k_i.
    dq = 2*t*eta*v
    mid = dq + 2*t*eta**2*A*g
    H = t**2*d - (k-dq)*t*A  # eta H at the start
    Hmid = H + 2*k*t*A-eta**2*t**2*A**2*g
    Ap = (1-k+mid)*C + Hmid
    Hp = H+t**2*(cp*d-2*eta**2*A**2*gb)
    dp = (k-dq)*Ap + Hp
    assert sp.expand(Ap).coeff(t, 1) == A
    assert sp.expand(dp).coeff(t, 1) == 0
    assert sp.expand(Ap).coeff(t, 2) == k*d+4*eta*A*v+eta**2*A**2*g
    rem = (1+k**2+cp)*d+4*k*eta*A*v+eta**2*A**2*(k*g-2*gb)
    assert sp.expand(dp-t**2*rem).coeff(t, 2) == 0
    print("neutral pair coefficients passed")


if __name__ == "__main__":
    check_grads()
    check_pair()
