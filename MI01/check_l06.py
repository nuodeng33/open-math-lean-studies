#!/usr/bin/env python3
"""L06: independent exact q=5/2 diagonal-Hessian diagnostics (not a proof)."""
from fractions import Fraction as F
from math import isqrt

def root(x):
    y = isqrt(x)
    assert y*y == x
    return F(y)

def norm(d):
    # Every input diagonal here is a list of nonnegative perfect squares.
    total = sum(root(x)**5 for x in d)
    m = 0
    while m**5 < total:
        m += 1
    assert m**5 == total
    return m*m

def kernel(x,y):
    a,b = root(x),root(y)
    if x == y:
        return 5*a/4,a/4
    return (a**5-b**5)/(x*x-y*y),x*y*(a-b)/(x*x-y*y)

def coeff(x,y,c,b):
    L,K = kernel(x,y)
    return L*(c*c+b*b)+2*K*b*c

def direct(x,y,c,b):
    # Differentiate Tr(T T*)^(5/4) before combining its two summands.
    a,d = root(x),root(y)
    dd = (a-d)/(x*x-y*y) if x!=y else (1/(4*a**3) if x else F(0))
    return a*c*c + d*b*b + dd*(x*b+y*c)**2

def test(name, A,D,C,B,rot,sgn,expect):
    # Replace C by C R and B by sgn R^t B. The optional R is the
    # rational 3-4-5 rotation on first and last axes.
    n = len(A)
    assert len(B)==len(C)==len(D)==n
    def R(i,j):
        if rot and i in (0,n-1) and j in (0,n-1):
            return F(3,5) if i==j else (F(4,5) if j==0 else F(-4,5))
        return int(i==j)
    total = F(0)
    for i in range(n):
        for j in range(n):
            x,y,c,b = A[i], D[j], C[i]*R(i,j), sgn*B[i]*R(i,j)
            z = coeff(x,y,c,b)
            assert z==direct(x,y,c,b)
            total += z
    delta = coeff(norm(A),norm(D),norm(C),norm(B))-total
    assert delta>=0 and (delta==0)==expect
    print(name, 'Delta2/q =', delta)

P = [4]*7+[1]*19+[0]
Q = P[::-1]
Z = [0]*len(P)
scale = lambda d,k: [k*k*x for x in d]
assert norm(P)==9 and norm(scale(P,2))==36
test('tensor',P,scale(P,2),scale(P,3),P,False,1,True)
test('tensor-one-side',P,scale(P,2),Z,P,False,1,True)
test('unequal-profiles',P,Q,P,P,False,1,False)
test('singular-rotation',P,P,P,P,True,1,False)
test('opposite-sign',P,P,P,P,False,-1,False)
test('missing-diagonal',P,Z,P,P,True,1,True)
test('anti-diagonal',Z,Z,Q,P,True,-1,True)
print("PASS: q=5/2, 7 exact tests; not an all-parameter certificate.")
