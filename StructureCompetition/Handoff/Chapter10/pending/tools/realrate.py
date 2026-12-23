"""Interval verification of the radial first derivatives at the five-mark construction.

Run with python-flint and the pinned nil_five44.py on the import path.
Rational and interval tests here provide data for Lean. They neither prove
the exhaustive fiber claim nor substitute approximate roots for exact ones.
"""
from itertools import combinations
from flint import arb, arb_mat, ctx, fmpq as Q
import nil_five44 as ex

ctx.prec = 350
slots = [k for k in range(3, 43) if k != 4]


def position(left, right):
    p = ex.p
    a, b = Q(left), Q(right)
    assert p(a)*p(b) < 0
    for _ in range(300):
        c = (a+b)/2
        if p(a)*p(c) < 0:
            b = c
        else:
            a = c
    assert p(a)*p(b) < 0
    return arb(a).union(arb(b))


def value(p, u):
    z = arb(0)
    for a in reversed(p.coeffs()):
        z = z*u + arb(a)
    return z


def shared():
    k = arb(ex.alpha).root(3)
    n = arb(ex.lam)/k
    return [k, k*ex.h, k*ex.j, n, n*ex.h, n*ex.j+k*k*ex.m, arb(ex.g), arb(ex.ell),
            arb(-1), arb(-5), arb(3)]


def mark(u, k, n):
    v = 1/u
    x = v*value(ex.P, u)
    y = value(ex.y, u)
    d = value(ex.B, u)-u*y
    m1 = k*value(ex.c0, u)
    k1 = k*value(ex.Z, u)
    m2 = n*value(ex.c0, u) + k*k*value(ex.d0, u)
    k2 = n*value(ex.Z, u) + k*k*value(ex.Zp, u)
    phi_u = k*value(ex.top(0), u)
    phi_u2 = (n*value(ex.top(0), u) + k*k*value(ex.sec(0), u)
              - (m1*m1-value(ex.D, u)*k1*k1)/4)
    assert 1 - 4*v*x > 0
    return v, [x, y, d, k1, m1-u*k1, k2, m2-u*k2, v*value(ex.phi3, u), v*value(ex.phi2, u),
               v*value(ex.pure(1), u), v*value(ex.pure(0), u), v*phi_u, v*phi_u2]


def secant(h, one, two):
    v, a = one
    w, b = two
    assert not (w-v).contains(0)
    slope = [(y-x)/(w-v) for x, y in zip(a, b, strict=True)]
    offset = [x-v*m for x, m in zip(a, slope, strict=True)]
    return h + offset + slope + [v+w, v*w]


class Poly:
    """Work in R[t,U,e,v] with U^4=e^2=0."""

    def __init__(self, d):
        self.d = d

    def __add__(self, other):
        z = self.d.copy()
        for k, a in other.d.items():
            z[k] = z.get(k, 0)+a
        return Poly(z)

    def __sub__(self, other):
        return self+(-1)*other

    def __rmul__(self, a):
        return Poly({k: a*b for k, b in self.d.items()})

    def __mul__(self, other):
        z = {}
        for (i, j, q, r), a in self.d.items():
            for (k, l, m, n), b in other.d.items():
                if j+l < 4 and q+m < 2:
                    key = (i+k, j+l, q+m, r+n)
                    z[key] = z.get(key, 0)+a*b
        return Poly(z)

    def part(self, r):
        return Poly({(i,j,k,0): a for (i,j,k,v), a in self.d.items() if v == r})

    def coeff(self, k, e):
        return arb(self.d.get((k//4,k%4,e,0), 0))


def dual(z, column):
    t = Poly({(1,0,0,0): arb(1)})
    u = Poly({(0,1,0,0): arb(1)})
    v = Poly({(0,0,0,1): arb(1)})
    a = [Poly({(0,0,0,0): x, **({(0,0,1,0): arb(1)} if q == column else {})})
         for q, x in enumerate(z)]
    k,h,j,n,i,b,g,ell,A,r,s = a[:11]
    sigma, pi = a[37:]
    H = t*t+k*t*u+n*t*u*u+g*u*u*u
    T = t*t*t+u*(h*t*t+j*t)+u*u*(i*t*t+b*t)+u*u*u*((g+n*h+k*i-2*k*n)*t+ell)
    x,y,d,k1,e1,k2,e2,c3,c2,c1,c0,d1,d2 = [q+v*m for q,m in zip(a[11:24],a[24:37])]
    N = H+y*t+k1*u+k2*u*u
    M = T+0.5*(d*t+e1*u+e2*u*u)
    V = x*N*N+N*M+v*M*M+c3*T+c2*H+c1*t+c0+d1*u+d2*u*u
    G = V.part(0)-pi*V.part(2)-sigma*pi*V.part(3)
    F = V.part(1)+sigma*V.part(2)+(sigma*sigma-pi)*V.part(3)-A*G
    P = F*G+r*T+s*H
    for q in slots:
        expected = ex.W[q//4] if q%4 == 3 else 0
        assert P.coeff(q,0).contains(arb(expected)), (q, P.coeff(q,0), expected)
    for q, val in zip((16,12,8,4),(-1,1,0,-1)):
        assert G.coeff(q,0).contains(val)
    return [P.coeff(q,1) for q in slots] + [G.coeff(q,1) for q in (16,12,8,4)]


def radial(z):
    rows = [list(t) for t in zip(*(dual(z, j) for j in range(39)))]
    J = arb_mat(rows[:39])
    S = arb_mat(rows[39:])
    assert not J.det().contains(0)
    D = arb_mat([[int(q == 3+4*i) for i in range(9)] for q in slots])
    return S*J.solve(D)


def main():
    h = shared()
    us = [position(a,a+1) for a in (-7,-5,0,1,3)]
    marks = [mark(u,h[0],h[3]) for u in us]
    result = {key: radial(secant(h,marks[key[0]],marks[key[1]]))
              for key in combinations(range(5),2)}
    for j in range(9):
        records = []
        for pair, rows in result.items():
            a = [abs(rows[i,j]) for i in range(4)]
            i = max(range(4), key=lambda u: float(a[u]))
            assert all(a[k] < a[i] for k in range(4) if i != k)
            records.append((a[i], pair, i))
        records.sort(key=lambda w: float(w[0]))
        print('column',j,'ok',all(r[0] < s[0] for r,s in zip(records,records[1:])))
        if j == 0:
            for a, pair, i in records:
                print(pair, i, a.str(18))


if __name__ == '__main__':
    main()
