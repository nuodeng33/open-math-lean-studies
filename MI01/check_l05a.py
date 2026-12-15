"""Exact polynomial certificate for L05a; Python 3 standard library."""
from fractions import Fraction as F
from math import comb, factorial


def values(x):
    # 0 < a < 1/3.  No removable endpoint divisions are used.
    a = F(x, 3*(1+x))
    d = 1-2*a+4*a*a
    A = d*(1-3*a)/(1-a)
    B = 2*(1+a)*(1-2*a)*(1-3*a)/a - A
    K = 81+10*(1-5*a)**2
    q = []
    for j in range(2, 7):
        n = 2*j-1
        D = (1-a*a)*((2-a/2)**n-(1+a/2)**n-(1-a/2)**n+(a/2)**n)
        c = A+B*a**(2*j)+(2*a)**(2*j)-(1-a)**(2*j)
        q.append(d*(j*D-K*c/(a*A))/factorial(2*j))
    p6 = sum(b*6**i for i, b in enumerate(q))
    dp6 = sum(i*b*6**(i-1) for i, b in enumerate(q) if i)
    return q[2], q[3], q[4], 4*q[2]*p6-dp6**2


def interpolate(vals):
    # Newton interpolation at the consecutive integers 1,...,N+1.
    coeff = [F(0)] * len(vals)
    basis = [F(1)]
    for k in range(len(vals)):
        for j, b in enumerate(basis):
            coeff[j] += vals[0] * b
        vals = [v-u for u, v in zip(vals, vals[1:])]
        # Update binom(X-1,k) to binom(X-1,k+1).
        basis = [u/(k+1)-v for u,v in zip([F(0)]+basis, basis+[F(0)])]
    return coeff


rows = [values(x) for x in range(1, 32)]
for col, (name, degree) in enumerate(zip(("q2","q3","q4","Delta"), (15,15,15,30))):
    vals = [(1+x)**degree * rows[x-1][col] for x in range(1,degree+2)]
    coeff = interpolate(vals)
    for x, val in enumerate(vals, 1):
        assert sum(c*x**k for k,c in enumerate(coeff)) == val
    beta = [c / comb(degree,k) for k,c in enumerate(coeff)]
    assert min(beta) > 0
    print(name, len(beta), "positive Bernstein coefficients; minimum", min(beta))
