"""Symmetric powers of a genuine rank-two kernel. Exact two-step bounds."""
import sys
from pathlib import Path
from itertools import combinations
from math import comb, lcm, factorial
from collections import defaultdict
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "SpinGain"))
from sg_exterior import D, EPS, P, ax, clean, mul, scale, shift, sign
from second_cert import data, sqrt_down, sqrt_up, m0sq

if not __debug__:
    raise RuntimeError("Run without -O.")

k = 1000
n = k*k
alpha, beta = F(3, 5), F(1, 2)
rho = F(16, 25)
t = rho*rho


def rescale(row, power):
    return {m: F(v, k**(power + m.bit_count()//2)) for m, v in row.items()}


def cross(a, b, weights, coef=1):
    """All outputs through exterior degree six. Integer accumulation."""
    for i, x in a.items():
        ic = i.bit_count()
        for j, y in b.items():
            diff = i ^ j
            count = diff.bit_count()
            if count > 6:
                continue
            shared = i & j
            v = x*y*coef
            p = (diff & i) | ((diff & j) << 16)
            bits = []
            rem = shared
            while rem:
                bit = rem & -rem
                rem -= bit
                bits.append(bit)
            for d in range(min(len(bits), (6-count)//2)+1):
                z = len(bits)-d
                w = (-1)**(z*(z-1)//2 + z*(ic-z))*v
                for keep in combinations(bits, d):
                    u = sum(keep)
                    weights[count+2*d][p | u | (u << 16)] += sign(shared-u, diff)*w


def table():
    return [defaultdict(int) for _ in range(7)]


def dot(a, b):
    return sum(x*b.get(i, 0) for i, x in a.items())


def low_norm(row):
    """exp(-D/2) applied to the normalized row, exterior degrees 0 to 6."""
    out = []
    for i in range(0, 7, 2):
        y = row[i].copy()
        for j in range(1, i//2 + 1):
            v = row[i-2*j]
            for _ in range(j):
                v = mul(D, v)
            y = ax(y, F(-1, 2)**j / factorial(j), v)
        out.append(sqrt_up(dot(y, y)))
    return out


def norm2(row):
    return sum(c*c*alpha**m.bit_count() for m, c in row.items())


def initial():
    ap, cp, hp, qa, qc, b, z, v = data(n)
    b, z, v = rescale(b, 0), rescale(z, 2), [rescale(u, 1) for u in v]
    rows = [{m: c*rho**m.bit_count() for m, c in row.items()} for row in [b, z]+v]
    denom = lcm(*(c.denominator for row in rows for c in row.values()))
    B, Z, *V = [{m: int(c*denom) for m, c in row.items()} for row in rows]

    def read(w, div=1):
        return {j: scale(1/(div*denom**2*rho**j), clean(w[j]))
                for j in range(0, 7, 2)}

    a, c = table(), table()
    cross(B, B, a)
    cross(B, Z, c, 16)
    cross(Z, B, c, 16)
    for row in V:
        cross(row, row, c, 9)
    a, c = read(a), read(c, 16)
    A = a[0][0]
    C = c[0][0]/A
    l = {j: scale(1/A, ax(c[j], -C, a[j])) for j in a}
    a = {j: scale(1/A, r) for j, r in a.items()}
    h0, d1 = dot(D, a[2])/16, dot(D, l[2])/16
    assert scale(h0, D) == a[2] and scale(d1, D) == l[2]
    assert A > 0 and h0 > 0 and C < 0 and d1 < 0

    def ev(poly, d=0):
        return sum(w*(t/k)**(i-d)*(1, i)[d] for i, w in poly.items() if i >= d)
    assert A == ev(ap) and C == ev(cp)/(n*A)
    assert h0 == ev(ap, 1)/(16*A*k)
    assert d1 == (ev(cp, 1)/n - C*ev(ap, 1))/(16*A*k)
    H = ev(hp)/(A*n)
    assert H > 0
    U = []
    for p, e, vi in zip(P, EPS, V):
        target = ax(p, e, shift(p, 16))
        w = table()
        cross(vi, B, w)
        cross(B, vi, w, e)
        vrow = {j: scale(1/A, r) for j, r in read(w).items()}
        assert not vrow[0] and vrow[2] == scale(H, target)
        U.append(low_norm(vrow))
    target0 = ax(P[0], 1, shift(P[0], 16))
    Dsq, Isq = mul(D, D), mul(target0, target0)
    assert dot(Dsq, Dsq) == 480 and dot(Isq, Dsq) == -32
    q = [(dot(x, a[4]), dot(x, l[4])) for x in (Isq, Dsq)]
    Bsq, Vsq = norm2(b), [norm2(u) for u in v]
    R = 2*sqrt_up(Bsq*norm2(z)) + m0sq/2*sum(Vsq) + abs(C)*Bsq
    L = 2*sqrt_up(m0sq*Bsq*max(Vsq))
    return (A, C, H, h0, d1, q, low_norm(a), low_norm(l),
            [max(col) for col in zip(*U)], Bsq, R, L)


def check(values, d, b2, u, *, n=n, t=t, b1=2160, tau_cap=10):
    A, C, H, h0, d1, q, BA, LA, VA, Bsq, R, L = values
    nu = (F(3, 2) + 4*b1**2)/n
    nu2 = F(3, 2*n)*(2*b2+1)**2
    c = F(d*(d+2), 3*n)
    kap = c/2
    E = c*(5*c-F(4, n))/4
    slo = nu-F(1, n)-C+c
    shi = slo+tau_cap
    assert nu2 > F(1, n) and slo > nu and E*slo > 2*kap**2*nu
    mlo = kap*sqrt_down(m0sq)*H/shi
    mhi = kap*sqrt_up(m0sq)*H/slo
    rlo = -2*sqrt_down(nu)*d1/(sqrt_up(m0sq)*H*shi)
    rhi = -2*sqrt_up(nu)*d1/(sqrt_down(m0sq)*H*slo)
    hmin, hmax = h0-d1/shi, h0-d1/slo
    assert 0 < hmin < hmax
    (pa, pl), (da, dl) = q
    qp = [-(pa-pl/s)/16 - h*h for s in (slo, shi) for h in (hmin, hmax)]
    qd = [-(da-dl/s)/16 + 15*h*h for s in (slo, shi) for h in (hmin, hmax)]
    hf = max(abs(hmin-F(1, 2)), abs(hmax-F(1, 2)))

    def norm(X, j):
        return sum(hf**i*comb(16, i)*X[j-i] for i in range(j+1))

    def na(j):
        return norm(BA, j)+norm(LA, j)/slo

    def np(j):
        return E*norm(LA, j)/slo**2

    def nv(j):
        return max(kap*sqrt_up(m0sq)*norm(VA, j)/slo,
                   2*kap*sqrt_up(nu)*norm(LA, j)/slo**2)

    def hs2(h):
        return 1+(t/alpha)**2+(h*beta)**2+(beta/alpha)**2*(1-h*t)**2

    j = max(hs2(hmin), hs2(hmax))
    op = ((j+sqrt_up(j*j-4*(beta/alpha)**2))/2)**8/A
    NA = op*(Bsq+R/slo)
    NU = op*max(kap*L/slo, 2*kap*sqrt_up(nu)*R/slo**2)
    NP = op*E*R/slo**2
    x = u/beta
    assert 0 < 2*x < 1
    v2 = F(9, 2)
    k4 = (2*na(2)*np(2)+v2*nv(2)**2)*u**4
    k6 = (2*na(3)*np(3)+v2*nv(3)**2)*u**6
    k8 = (2*NA*NP+v2*NU**2)*x**8
    da = na(2)**2*u**4 + na(3)**2*u**6 + NA**2*x**8
    du = ((na(2)*nv(3)+na(3)*nv(2))*u**4 + 2*NA*NU*x**6/beta)/mlo
    assert da < 1
    absC = 8*mhi**2*(8+rhi**2)*u**2+k4+k6+k8
    s2max = nu2+F(1, n)+2*(c+E/slo)+absC/(1-da)
    hlo = 1+min(qp)*u**2-du
    hhi = 1+max(qp)*u**2+du
    assert hlo > 0 and max(qp) > min(qd) and 0 < rlo < rhi
    loss = (rhi*(max(qp)-min(qd))*u*u + (1+rhi)*du)/hlo
    signal = 16*mlo*(8+rlo**2)*u
    err = (4*k4+6*k6+8*k8+8*absC*da/(1-da))/(mlo*u)
    gain = sqrt_down(nu2)*(signal-err)/(16*s2max*hhi)
    assert signal > err and gain > 0
    return rlo-loss, gain, gain-loss


if __name__ == "__main__":
    values = initial()
    cases = [
        (500, 180, 17, ".45802", ".0000289", ".0000146"),
        (1200, 420, 40, ".45315", ".000160", ".0000814"),
        (2400, 840, 67, ".43637", ".000501", ".000276"),
        (3000, 1050, 77, ".42461", ".000686", ".000385"),
        (4000, 1400, 98, ".40114", ".001058", ".000525"),
        (6000, 2351, 100, ".34696", ".001302", ".000855"),
        (8000, 3318, 110, ".29169", ".001508", ".001046"),
        (10000, 4330, 120, ".24208", ".001628", ".001157"),
        (12000, 5362, 130, ".20039", ".001692", ".001209"),
    ]
    for d, b, ui, *claims in cases:
        assert d > 0 and d % 2 == 0
        bounds = check(values, d, b, F(ui, 10000))
        assert all(x > F(y) for x, y in zip(bounds, claims))
        print("98 PASS. d =", d, "first >", claims[0], "new >", claims[1], "net >", claims[2])
