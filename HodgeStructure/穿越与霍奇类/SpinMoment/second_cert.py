"""Two successive rank-two transforms: finite rational inequalities."""
import sys
from pathlib import Path
from math import comb, isqrt
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "SpinGain"))
from sg_exterior import (
    EPS, M, P, VIN, W, WIN, ax, dual_column, fm, inner, lower, mul, parity,
    scale, sumof, wpow,
)
from sg_power import signed_square, read

if not __debug__:
    raise RuntimeError("Run without -O.")

I = P[0]
J = sumof(*(scale(F(e, 128), fm(vi, dual_column(vi))) for e, vi in zip(EPS, VIN)))
Z0 = sumof(J, scale(2, W))
V = [parity(m, 2) for m in M]
m0sq = F(9, 8)


def insert(x, y):
    a, b = mul(I, x), mul(I, y)
    return sumof(inner(mul(I, a), y), inner(x, mul(I, b)), scale(2, inner(a, b)))


def data(n):
    b = wpow(n)
    v = [scale(n, mul(wpow(n-1), m)) for m in V]
    z = sumof(scale(n, mul(wpow(n-1), Z0)),
              scale(m0sq/2*comb(n, 2), mul(wpow(n-2), signed_square(V))))
    a, c, h = read(b, z, v, m0sq)
    qa = insert(b, b)
    qc = sumof(scale(2, insert(b, z)), *(scale(m0sq/2, insert(u, u)) for u in v))
    return a, c, h, qa, qc, b, z, v


def sqrt_down(x):
    D = 10**18
    return F(isqrt(x.numerator*D*D//x.denominator), D)


def sqrt_up(x):
    return sqrt_down(x) + F(1, 10**18)


def check(k, offset, y2, first, lower_second, lower_gain):
    n = k*k
    a, c, h, qa, qc, b, z, v = data(n)
    t = F(40908, 10**5*k)

    def ev(poly, d=0):
        return sum(w*t**(i-d)*(1, i, i*(i-1))[d] for i, w in poly.items() if i >= d)

    A = ev(a)
    C = ev(c)/A
    H = ev(h)/A
    d = (ev(c, 1) - C*ev(a, 1))/(16*A)
    assert A > 0 and H > 0 and d < 0
    nu = F(3, 2) + 4*offset*offset
    slo = nu-1-C
    shi = slo + 10*n
    assert slo > nu
    mlo = sqrt_down(m0sq)*H/(2*shi)
    mhi = sqrt_up(m0sq)*H/(2*slo)
    rlo = -2*sqrt_down(nu)*d/(sqrt_up(m0sq)*H*shi)
    rhi = -2*sqrt_up(nu)*d/(sqrt_down(m0sq)*H*slo)
    h0 = ev(a, 1)/(16*A)
    hmin, hmax = h0-d/shi, h0-d/slo
    assert hmin > 0

    # Q = 1/s. Bound linear terms at endpoints, and square terms separately.
    def linear(s):
        f = ax(scale(1+C/s, a), -1/s, c)
        g = ax(scale(1+C/s, qa), -1/s, qc)
        dp = -(ev(g)/(A*t**4)+16/t**2-2*ev(f, 1)/(A*t))/16
        dd = -ev(f, 2)/(16*A)
        return dp, dd

    p0, d0 = linear(slo)
    p1, d1 = linear(shi)
    qP_upper = max(p0, p1) - hmin**2
    qD_lower = min(d0, d1) + 15*hmin**2
    qP_lower = min(p0, p1) - hmax**2


    # Weighted Euclidean norms of the three rows after the first transform.
    alpha = F(3, 5*k)
    beta = F(1, 2*k)

    def norm2(x):
        return sum(c*c*alpha**i.bit_count() for i, c in x.items())

    B = norm2(b)
    U = [norm2(u) for u in v]
    R = 2*sqrt_up(B*norm2(z)) + m0sq/2*sum(U) + abs(C)*B
    L = max(2*sqrt_up(m0sq*B*m) for m in U)
    def hs2(hh):
        return 1+(t/alpha)**2+(hh*beta)**2+(beta/alpha)**2*(1-hh*t)**2
    j = max(hs2(hmin), hs2(hmax))
    op = ((j+sqrt_up(j*j-4*(beta/alpha)**2))/2)**8/A
    NA = op*(B+R/slo)
    NU = max(op*L/(2*slo), op*sqrt_up(nu)*R/slo**2)
    NP = op*R*max(abs(2*nu-slo), abs(2*nu-shi))/(4*slo**3)

    u = y2/n
    x = u/beta
    assert 2*x < 1
    delta_A = NA**2*x**4
    delta_U = 2*NA*NU*x**4/(beta*mlo)
    delta_C = (2*NA*NP + F(9, 2)*NU**2)*x**4
    assert delta_A < 1
    absC = 8*mhi**2*(8+rhi**2)*u**2 + delta_C
    assert absC/(1-delta_A) < F(1, 2)
    s2max = F(5, 2)+(shi-nu)/(2*slo**2)+absC/(1-delta_A)
    Hp_lo = 1 + qP_lower*u**2 - delta_U
    Hp_hi = 1 + qP_upper*u**2 + delta_U
    assert Hp_lo > 0 and qP_upper > qD_lower
    loss = (rhi*(qP_upper-qD_lower)*u*u + (1+rhi)*delta_U)/Hp_lo
    signal = 16*mlo*(8+rlo**2)*u
    err = 4*(delta_C + absC*delta_A/(1-delta_A))/(mlo*u)
    gain = sqrt_down(F(3, 2))*(signal-err)/(16*s2max*Hp_hi)
    assert signal > err and 0 < rlo < rhi and mlo > 0
    assert rlo - loss > first
    assert gain > lower_second
    assert gain - loss > lower_gain
    print("96 PASS. n =", n, "first >", first, "new >", lower_second, "net >", lower_gain)


if __name__ == "__main__":
    cases = [
        (4, 9, "0.0007", "0.4243", "2.9e-6", "2.7e-6"),
        (10, 22, "0.0015", "0.45343", "1.07e-6", "9.3e-7"),
        (100, 216, "0.008", "0.459012", "6.3e-8", "2.9e-8"),
        (1000, 2160, "0.008", "0.459067", "6.5e-10", "3.3e-10"),
        (100000, 216003, "0.008", "0.459068", "6.5e-14", "3.3e-14"),
    ]
    for k, b, *limits in cases:
        check(k, b, *map(F, limits))
