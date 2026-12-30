"""Second extraction after the single pure helper of Note 99."""
import sys
from pathlib import Path
from math import lcm
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "SpinGain"))
from sg_exterior import D, EPS, P, ax, clean, mul, scale, shift
from sym_cert import check, cross, dot, low_norm, norm2, table
from aux_table import auxiliary
from cross_aux import data as active
from second_cert import data, sqrt_up, m0sq

if not __debug__:
    raise RuntimeError("Run without -O.")

k = 10000
n = k*k
rho = F(67553, 100000)
t = rho*rho


def rescale(row, power):
    return {m: F(v, k**(power + m.bit_count()//2)) for m, v in row.items()}


def initial():
    _, _, _, _, _, b, z, v = data(n)
    X = auxiliary()
    ap, cp, hp = active(n, X)
    b, z, v = rescale(b, 0), rescale(z, 2), [rescale(u, 1) for u in v]
    rows = [{m: c*rho**m.bit_count() for m, c in row.items()} for row in [b, z]+v]
    rows.insert(0, X)
    denom = lcm(*(c.denominator for row in rows for c in row.values()))
    G, B, Z, *V = [{m: int(c*denom) for m, c in row.items()} for row in rows]

    def read(w, div=1):
        return {j: scale(1/(div*denom**2*rho**j), clean(w[j]))
                for j in range(0, 7, 2)}

    a, c = table(), table()
    cross(B, G, a)
    cross(Z, G, c)
    a, c = read(a), read(c)
    A = a[0][0]
    C = c[0][0]/A
    l = {j: scale(1/A, ax(c[j], -C, a[j])) for j in a}
    a = {j: scale(1/A, r) for j, r in a.items()}
    h0, d1 = dot(D, a[2])/16, dot(D, l[2])/16
    assert scale(h0, D) == a[2] and scale(d1, D) == l[2]
    assert A > 0 and h0 > 0 and C < 0 and d1 < 0

    def ev(poly, d=0):
        return sum(w*(rho/100)**(i-d)*(1, i)[d] for i, w in poly.items() if i >= d)
    assert A == ev(ap) and C == ev(cp)/(n*A)
    assert h0 == ev(ap, 1)/(16*A*rho*100)
    assert d1 == (ev(cp, 1)/n - C*ev(ap, 1))/(16*A*rho*100)
    H = ev(hp)/(A*n)
    assert H > 0
    U = []
    for p, e, vi in zip(P, EPS, V):
        target = ax(p, e, shift(p, 16))
        w = table()
        cross(vi, G, w)
        vrow = {j: scale(1/A, r) for j, r in read(w).items()}
        assert not vrow[0] and vrow[2] == scale(H, target)
        U.append(low_norm(vrow))
    target0 = ax(P[0], 1, shift(P[0], 16))
    Dsq, Isq = mul(D, D), mul(target0, target0)
    assert dot(Dsq, Dsq) == 480 and dot(Isq, Dsq) == -32
    q = [(dot(x, a[4]), dot(x, l[4])) for x in (Isq, Dsq)]
    Gsq = norm2({m:x/rho**m.bit_count()for m,x in X.items()})
    Bsq = sqrt_up(norm2(b)*Gsq)
    R = sqrt_up(Gsq*norm2(z)) + abs(C)*Bsq
    L = sqrt_up(m0sq*Gsq*max(norm2(u)for u in v))
    return (A, C, H, h0, d1, q, low_norm(a), low_norm(l),
            [max(col) for col in zip(*U)], Bsq, R, L)


if __name__ == "__main__":
    values = initial()
    cases = [
        (4, 2, ".51410012", "2.28e-11", "1.29e-11"),
        (100, 34, ".514099", "1.30e-8", "6.93e-9"),
        (1200, 400, ".513946", "1.86e-6", "9.80e-7"),
        (6000, 2000, ".51028", ".0000458", ".0000237"),
        (10000, 3334, ".50363", ".0001232", ".0000619"),
        (24000, 8000, ".45904", ".0005729", ".0001729"),
    ]
    for d, b, *claims in cases:
        assert d > 0 and d % 2 == 0
        bounds = check(values, d, b, F(d, 3500000), n=n, t=t, b1=14205, tau_cap=5)
        assert all(v > F(x) for v, x in zip(bounds, claims))
        print("101 PASS. d =", d, "first >", claims[0], "new >", claims[1], "net >", claims[2])
