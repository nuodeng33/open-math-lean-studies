"""Kummer line index checks. Every test has an exact nonzero witness.
Coordinates in order x,y,u,v, where u=(z-w)/sqrt(2), v=(-z-w)/sqrt(2).
The script includes diagonal passive partners even though the double coupling
uses only the first 148 matrices.
"""
if not __debug__: raise RuntimeError("run without -O")
import itertools
from fractions import Fraction as F

def pool():
 D={}
 for s,t,m,a,b,i,j in itertools.product([1,-1],[1,-1],[1,-1],[4,-2],[4,-2],[0,1],[0,1]):
    # exponents of G(s), G(t)^dual
    A=s*(-2 if i else 1);B=-t*(-2 if j else 1)
    PX=m+2*((t-s)+s*(1-i)-t*(1-j))
    assert PX%2
    z=[1,-s,0,0];w=[0,0,1,-t];u=[1,0,0,0] if s==1 else [0,1,0,0];v=[0,0,1,0] if t==1 else [0,0,0,1]
    forms=[[A,z],[B,w],[s*a,u],[-t*b,v]]
    for coeff in ([0,1,-1] if i and j else ([0,1] if i or j else [0])):
       r=[i*x+coeff*j*y for x,y in zip(z,w)]
       U=forms+[[-F(6,PX)*int(bool(coeff)),r]]
       M=tuple(tuple(sum(a*x[k]*x[l] for a,x in U)for l in range(4))for k in range(4))
       D[M]=(s,t,m,a,b,i,j,coeff)
 return D
def line(s,g,b):
 return ((s*(g+(b if s==1 else 0)),-g),(-g,s*(g+(b if s==-1 else 0))))
def block(A,B):return tuple(row+(0,0)for row in A)+tuple((0,0)+row for row in B)
def passive():
 return {block(line(s,g,a),line(t,h,b)):(s,t,g,a,h,b)for s,g,a,t,h,b in itertools.product([1,-1],[-2,1],[4,-2],[1,-1],[-2,1],[4,-2])}
D=pool()
print("coupled",len(D),"passive",len(passive()))

# 65537 has primitive eighth roots. Everything below is exact modular arithmetic.
P=65537
i=pow(3,(P-1)//4,P)
sqrt2=pow(3,(P-1)//8,P)
sqrt2=(sqrt2+pow(sqrt2,-1,P))%P
assert i*i%P==P-1 and sqrt2**2%P==2
def red(v):return v.numerator*pow(v.denominator,-1,P)%P
def mm(A,B):return tuple(tuple(sum(a*b for a,b in zip(r,c))%P for c in zip(*B))for r in A)
def tr(A):return tuple(zip(*A))
def add(A,a,B,b):return tuple(tuple((a*x+b*y)%P for x,y in zip(r,s))for r,s in zip(A,B))
Iv=tuple(tuple(int(i==j)for j in range(4))for i in range(4))
J=((0,0,-1,1),(0,0,1,1),(1,-1,0,0),(-1,-1,0,0))
N=((0,0,1,1),(0,0,1,-1),(1,1,0,0),(1,-1,0,0))
assert mm(J,N)==mm(N,J)
assert mm(J,J)==add(Iv,-2,Iv,0)
assert mm(N,N)==add(Iv,2,Iv,0)
def g(k,t):
 c,s=red(F(1-2*k*k,1+2*k*k)), red(F(2*k,1+2*k*k))
 d,h=red(F(1+2*t*t,1-2*t*t)), red(F(2*t,1-2*t*t))
 return mm(add(Iv,c,J,s),add(Iv,d,N,h))
def det4(M):
 (a,b,c,d),(e,f,g,h),(i,j,k,l),(m,n,o,p)=M
 return ((a*f-b*e)*(k*p-l*o)-(a*g-c*e)*(j*p-l*n)+(a*h-d*e)*(j*o-k*n)
 +(b*g-c*f)*(i*p-l*m)-(b*h-d*f)*(i*o-k*m)+(c*h-d*g)*(i*n-j*m))%P
def mod(M):return tuple(tuple(red(x)for x in row)for row in M)
def move(M,V):return mm(mm(V,M),tr(V))
def diag(d):return tuple(tuple(d[i] if i==j else 0 for j in range(4))for i in range(4))
def dual(M):
 return tuple(tuple(a if j<2 else -a for j,a in enumerate(row))for row in M)
E=[mod(dual(Q))for Q in passive()]
assert len(E)==36 and len(D)==148
L=list(map(mod,D))+E
for t in [F(6,29),F(-6,29)]:
 for a in L:
    for b in E:
       assert det4(add(move(a,g(F(0),t)),1,b,i))
print('PASS 2 x (148+36) x 36 line indices')
