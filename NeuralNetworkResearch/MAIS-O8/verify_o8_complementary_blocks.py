"""Prescribed mixed sign products only. No orbit realization is assumed."""
from itertools import product
import sympy as sp
import mpmath as mp


def blocks(n, offset, pattern):
    half = ([1,-1]*(n//2) if pattern==0 else [1]*(n//2)+[-1]*(n//2))
    odd = ([2,-1,-1]*(n//3))
    return half, odd[offset:]+odd[:offset]


def tangent(s,k):
    c,p,q = sp.symbols("c p q")
    D = sp.zeros(6)
    D[0,0],D[1,1] = -p,-q
    D[0,1] = D[1,0] = -c
    D[0,2] = D[2,0] = -sp.sqrt(sp.Rational(517,2))
    D[1,3] = D[3,1] = -sp.sqrt(sp.Rational(2090,3))
    D[0,5] = D[5,0] = -sp.sqrt(sp.Rational(5,2))*s
    D[1,4] = D[4,1] = sp.sqrt(21)*k/3
    return D


def jets():
    reflected = sp.diag(1,1,1,1,1,-1)
    for s,k in product((1,-1),(2,-1)):
        assert reflected*tangent(s,k)*reflected==tangent(-s,k)
    for n,r,x in product((6,12,18,48),range(3),range(2)):
        first,odd = blocks(n,r,x)
        total = sum((tangent(s,k) for s,k in zip(first,odd)), sp.zeros(6))
        assert total==n*tangent(0,0)


def matrix(t,C,signs,odd,neg):
    # Physical basis (A1,A2,D1,D2,Z2,Z1) in t=eta*eps/50 units.
    M = mp.eye(6)
    for x,y in zip(signs,odd,strict=True):
        J = mp.eye(6)
        J[:2,:2] -= t*C
        J[0,2] = J[2,0] = -t*mp.sqrt(mp.mpf(517)/2)
        J[1,3] = J[3,1] = -t*mp.sqrt(mp.mpf(2090)/3)
        J[0,5] = J[5,0] = -t*mp.sqrt(mp.mpf(5)/2)*x*neg
        J[1,4] = J[4,1] = t*mp.sqrt(21)*y/3
        M = J*M
    return M


def check(n,r,x,j):
    t = mp.mpf(2)**(-28)
    signs,odd = blocks(n,r,x)
    p = mp.mpf(2683)/80
    q = mp.mpf(2)**(-j)
    c = 8546*mp.sqrt(p*q/(2368*39606))
    C = mp.matrix([[p,c],[c,q]])
    M = matrix(t,C,signs,odd,1)
    J = mp.diag([1]*5+[-1])
    assert mp.norm(J*M*J-matrix(t,C,signs,odd,-1))<mp.eps**.75
    P0 = M[:5,:5]
    eig,left,right = mp.eig(P0,left=True,right=True)
    i = min(range(5),key=lambda i:mp.re(eig[i]))
    assert abs(mp.im(eig[i]))<mp.sqrt(mp.eps)
    v = right[:,i]*mp.sign(mp.re(right[0,i]))
    psi = left[i,:].T/mp.fdot(left[i,:],v)
    assert mp.re(psi[0])>.5 and mp.re(v[0])>.5
    assert mp.re(psi[1])>c/100 and mp.re(v[1])>c/100
    assert abs(psi[4])<1000*c*n*t
    for k in range(10):
        m = 2**k
        P,a,b,d = M[:5,:5],M[:5,5],M[5,:5].T,M[5,5]
        assert max(mp.norm(a),mp.norm(b))<10**4*(n*t)**2
        assert mp.norm(P-P0**m)<10**8*m*(n*t)**4
        M = J*M*J*M
        assert mp.norm(M[:5,:5]-P*P+a*b.T)<mp.sqrt(mp.eps)
        assert mp.norm(M[:5,5]-(P-d*mp.eye(5))*a)<mp.sqrt(mp.eps)
        assert mp.norm(M[5,:5]-b.T*(d*mp.eye(5)-P))<mp.sqrt(mp.eps)
        assert abs(M[5,5]-d*d+mp.fdot(a,b))<mp.sqrt(mp.eps)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    jets()
    mp.mp.dps = 125
    cases = 0
    for args in product((6,12,18,48),range(3),range(2),(0,32,110)):
        check(*args)
        cases += 1
    print("Exact balanced identities PASS. Spectral examples",cases,"dyadic levels",10*cases)
