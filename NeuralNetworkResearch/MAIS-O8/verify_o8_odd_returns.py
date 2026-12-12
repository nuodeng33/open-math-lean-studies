"""Rational coefficient identities, weighted counts and reset checks for odd slopes."""
from fractions import Fraction as Q
from math import log
from verify_o8_bounded_offsets import data, dot
from verify_o8_switch_returns import scan


def theta(r, K):
    return Q(r*r-1, 24*r)*(1-2*K*K/(r*r))


def coefficients(r):
    p = (r+1)//2
    y = s = g = 0
    for j in range(1, r+1):
        c = Q(p, r)-int(y >= 0)
        z = y+c
        assert z == (Q(j//2, r) if j%2 == 0 else -Q((r-j)//2, r))
        s += (r-j+1)*z
        g += y*z*c
        y = z
    assert y == 0
    assert s == -Q(r*r-1, 24)
    assert g == -Q(r*r-1, 12*r*r)
    assert theta(r, Q(51,100)) > 0
    if r <= 23:
        assert theta(r, Q(0)) < Q(96,100)
    else:
        assert theta(r, Q(51,100)) > Q(103,100)


def approximate_weight(r, d):
    # Evaluate the asymptotic model of the word-weight estimate.
    from math import exp, expm1
    n = log(1/(r*d))/(r*d)
    den = -expm1(-2*r*d)
    return (1+1/den)*exp(-2*r*d*n)/den


def trap_model(r, d, K):
    # Scalar continuation with a bounded fourth-order perturbation per block.
    t = float(theta(r, K))
    M = t/(t-1)
    n0 = int(log(M)/(r*d))
    a = (r+1)/(2*r)
    def block(z, positive):
        for j in range(r):
            side = positive if j == 0 else (j%2 == 0)
            if j == 1 and not positive:
                side = True
            c = a-int(side)
            z = (z+c)/(1-d+(K*d)**2*c*z)
        return z
    scale = r*t*d*d
    def run(u, fixed):
        y = block(-u*scale, False)
        n = 0
        while (n < n0 if fixed else y > 0):
            y = block(y, True)
            if not fixed:
                y += d**4*(1 if n%3 else -1)
            n += 1
            assert n < 2*n0
        return -y/scale, n
    phase = run(0, True)[0]
    u = 0.43
    for j in range(5):
        v, n = run(u, False)
        assert 0 < v < 1.05
        assert abs(v-(M*u+phase+n-n0)) < 0.08
        u = v


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for r in range(3, 502, 2):
        coefficients(r)
    for r in range(3, 24, 2):
        assert abs(approximate_weight(r, 1e-6)-0.25) < 0.0001
    print("250 exact coefficient identities, 11 short-denominator weight limits PASS")
    for r in (25, 27, 51):
        trap_model(r, 1e-5, 0.4)
    print("15 perturbed scalar trap returns PASS")
    assert sum(dot(x,(21,-1,-3))>0 for x,y in data(6)) == 32
    for L in (5,6):
        rows = list(scan(L))
        assert len(rows) == {5:2, 6:5}[L]
        assert all(8*m < J**2 for X,interval,a,b,m,J in rows)
        for X,interval,a,b,m,J in rows:
            assert (Q(a,interval[0])+b)/m == 1
    assert (Q(666)/Q(9,10)-693)/62 == Q(47,62)
    print("Seven transverse-ratio bounds including the 9/10 endpoint PASS")
