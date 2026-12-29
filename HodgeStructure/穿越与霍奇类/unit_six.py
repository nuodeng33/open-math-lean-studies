"""Exterior algebra verification for the rank-six bundle on E^4."""
from itertools import product
from collections import defaultdict
if not __debug__: raise RuntimeError("Do not use -O")
def add(*pieces):
    s=defaultdict(int)
    for factor,X in pieces:
        for I,k in X.items():
            s[I]+=factor*k
    return {i:v for i,v in s.items() if v}
def prod(P,Q):
    pieces=[]
    for u,c in P.items():
        for v,d in Q.items():
            if set(u).intersection(v):continue
            s=sum(i>j for i in u for j in v)
            pieces.append(((-1)**s*c*d,{tuple(sorted(u+v)):1}))
    return add(*pieces)
def atom(i,j,s=1):
    return {(i,j):s}
def square(X):return prod(X,X)
def fixed(i):
    a,b,c,d=[4*i+j for j in range(4)]
    return [add((1,atom(a,b)),(1,atom(c,d))),
            add((1,atom(a,c)),(-1,atom(b,d))),
            add((1,atom(a,d)),(1,atom(b,c))),
            add((1,atom(a,c)),(1,atom(b,d))),
            add((1,atom(a,d)),(-1,atom(b,c))),
            add((1,atom(a,b)),(-1,atom(c,d)))]
p=fixed(0);q=fixed(1)
di=add((1,p[5]),(1,q[5]))
dz=add((1,p[5]),(-1,q[5]))
dx={(0,5):1,(1,4):-1,(2,7):-1,(3,6):1}
forms=[add((1,p[i]),(1,q[i]))for i in range(5)]+[dz,dx]

def matrix(P):
    m=[[0]*8 for i in range(8)]
    for (i,j),x in P.items():
        m[i][j]=x;m[j][i]=-x
    return m
def matmul(A,B):
    return [[sum(t*x for t,x in zip(row,v))for v in zip(*B)]for row in A]
def negative(A):
    return [[-x for x in row]for row in A]
pms=[matrix(f)for f in forms]
assert matmul(pms[3],pms[4]) in (matrix(di),negative(matrix(di)))
for i,A in enumerate(pms):
    assert matmul(A,A)==[[-int(j==k)for k in range(8)]for j in range(8)]
    for j,B in enumerate(pms[:i]):
        assert matmul(A,B)==(matmul(B,A)if j<3<=i else negative(matmul(B,A)))
twice=add(*[(1 if i<3 else -1,square(A))for i,A in enumerate(forms)])
three=add(*[(3,square(A))for A in (di,dz,dx)])
assert twice==add((-1,three))
for A in (di,dz,dx):
    assert square(square(A))=={tuple(range(8)):24}
assert square(twice)=={tuple(range(8)):4*9*14}
print('PASS: seven axes, three line squares, volume, twice Omega squared.')
