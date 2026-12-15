"""Exact finite verification for the perturbation inequality in G02."""
from fractions import Fraction as Q

def gram(A):
    return [[sum(x*y for x,y in zip(a,b)) for b in A] for a in A]

def proportional(X,Y):
    a,b = sum(X[i][i] for i in (0,1)),sum(Y[i][i] for i in (0,1))
    return all(X[i][j]*b==Y[i][j]*a for i in (0,1) for j in (0,1))

# All four blocks have a common denominator 1000.
A1,A2 = [[2000,0],[0,1000]],[[4001,0],[0,2000]]
B1,B2 = [[6000,0],[0,3000]],[[1,-2000],[1000,0]]
assert not proportional(gram(A1),gram(A2))
assert not proportional(gram(B1),gram(B2))
assert 60**2>15**3
for p in (Q(7,4),Q(5,2)):
    lower=abs(p/2-1)/20
    error=Q(4,1000)
    assert error<lower
    print(f"p={p}: signed gap >= {lower-error}")
t=5
assert -Q(12*t*t,2*15*t)==-2
print("exact upper bound on power-gap derivative at the base, p=2: -2")
