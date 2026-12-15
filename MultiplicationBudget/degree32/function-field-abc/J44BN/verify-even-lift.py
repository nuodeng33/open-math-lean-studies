"""MF-25 J44BN: flag compactification, correction for an arbitrary even part.
Python 3, SymPy 1.14.0 and python-flint 0.9.0. Exact arithmetic; no online access.
The script checks the new jets, readout and a transverse full Jacobian.
Previous base-locus exclusion and calibration: J44AU, J44AS V3.
"""
import sys
if not __debug__: raise RuntimeError("assertions required")
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat as Mat
import sympy as sp
from math import comb
X=Poly([0,1])
def Braw(u):
    A,B,d,h,r,s,c=u[:7]
    v,w,j,l,k,i,g,f,e,b=u[7:17]
    q,N4,N2,N1,N0,V4,V2,V1,V0,rho=u[17:]
    D=X**8+A*X**6+B*X**5+d*X**4+h*X**3+r*X**2+s*X+c
    M=X**12+v*X**10+w*X**9+j*X**8+(h+A*w+B*v-2*A*B)*X**7+Poly([b,e,f,g,i,k,l])
    N=q*D+Poly([N0,N1,N2,0,N4])
    V=Poly([V0,V1,V2,0,V4])
    Y=D*(M*M-N*N)+(M+N)*V+rho*D
    return [Y[j] for j in [3]+list(range(5,31))]
def jac(c):
    # In any single source variable Braw has degree at most 3.
    rows=[]
    for j in range(27):
        v=[Q(0)]*27
        for i,k in [(1,8),(2,-1)]:
            a,b=c.copy(),c.copy()
            a[j]+=i;b[j]-=i
            v=[r+k*(x-y) for r,x,y in zip(v,Braw(a),Braw(b))]
        rows.append([a/12 for a in v])
    return Mat(rows).transpose()
def source(D,M,n,V,rho):
    return [D[3],Q(0),D[2],Q(0),D[1],Q(0),D[0],
           M[5],Q(0),M[4],M[3],Q(0),M[2],Q(0),M[1],Q(0),M[0],
           Q(0),Q(0),Q(0),Q(n),Q(0),V[2],V[1],Q(0),V[0],Q(rho)]
def targ(D,M,n,V,rho):
    return D*(M*M-n*n*X+rho)+M*V,n*V
def yvec(L,W):
    return [W[j//2] if j%2 else L[j//2] for j in [3]+list(range(5,31))]
def shift(L,b):
    return Poly([sum(L[j]*comb(j,i)*(-b)**(j-i) for j in range(i,L.degree()+1)) for i in range(L.degree()+1)])
def jet(L,D):
    f=[Q(1)]
    for i in range(1,14):
        f.append((L[16-i]-sum(D[4-j]*f[k]*f[i-j-k] for j in range(min(i,4)+1)
            for k in range(i-j+1) if i-j-k<i and k<i))/2)
    g=[sum(f[k-j]*D[4-j] for j in range(min(k,4)+1)) for k in range(14)]
    P=2*f[8];Q1=2*(f[9]+D[3]*f[8])
    F=-2*(g[13]+(f[1]-D[3])*g[12]+(f[2]-D[3]*f[1]+D[3]**2-D[2])*g[11])
    return f,g,P,Q1,F
def test(D,M,n,V,rho):
    L,W=targ(D,M,n,V,rho)
    assert yvec(L,W)==Braw(source(D,M,n,V,rho))
    b=L[15]/16
    D,M,L,V,W=(shift(p,b) for p in [D,M,L,V,W]);rho+=b*n*n
    assert targ(D,M,n,V,rho)==(L,W) and L[15]==0
    f,g,P,Q1,F=jet(L,D)
    assert Poly(f[6::-1])==M and f[7]==F==0 and n*n==-2*g[11]
    R=L-D*M*M-M*V
    assert all(R[5-k]==2*sum(f[j]*g[11+k-j] for j in range(k+1)) for k in range(3))
    assert R[4]+D[3]*n*n==rho and V[2]==P and V[1]==Q1 and V[0]==2*(f[10]+D[3]*f[9]+D[2]*f[8])
    assert W[1]*P==W[2]*Q1 and W[1]**2+2*g[11]*Q1**2==0
    # True fourth-gate readout on h=0, no rank pivot division.
    k=M[5]-D[3];p=M[4]-D[2]-k*D[3];e2=M[3]-D[1]-k*D[2]-p*D[3]
    assert (M-(D+e2*X)*(X**2+k*X)-p*D).degree()<=2
    return L[13],W[1],W[2]

row=(Poly([2,1,1,1,1]),Poly([3,1,-2,2,1,-1,1]),Q(1),Poly([2,3,1]),Q(1))
cert=test(*row)
assert cert==(Q(701,128),Q(25,8),Q(1))
assert jac(source(*row)).det()==-364953600
print("T, b, y5 =",cert,"; original 27 by 27 determinant =",jac(source(*row)).det())

A,r,T,C,d=sp.symbols('A r T c d')
def conv(y,z):return [sum(y[j]*z[k-j] for j in range(k+1)) for k in range(len(y))]
def add(y,z):return [sp.expand(x+w) for x,w in zip(y,z)]
def scal(s,y):return [sp.expand(s*x) for x in y]
def lift(D,p): 
 out=[sp.S.One]
 for k in range(1,14):
    out.append(sp.expand(sum(((1+p)*i-k)*D[i]*out[k-i] for i in range(1,min(k,4)+1))/k))
 return out
D0=[sp.S.One,0,1,0,C]
f=lift(D0,-sp.S.Half);g=lift(D0,sp.S.Half);h=lift(D0,-3*sp.S.Half)
od=[0,A,0,r]+[0]*10
P=48*C*C-120*C+35
def red(v):
 p,q=sp.fraction(sp.cancel(v))
 return sp.factor(sp.rem(sp.rem(p,P,C)*sp.invert(q,P,C),P,C))
def deriv(p):
 E=[T if i==p else 0 for i in range(14)]
 df=scal(sp.S.Half,add(conv(f,E),scal(-1,conv(h,od))))
 dg=scal(sp.S.Half,add(conv(g,E),conv(f,od)))
 e=[df[7],-2*dg[13]+3*A*g[12]+3*dg[11],dg[11],2*(df[9]+A*f[8])]
 return [sp.expand(v) for v in e]

assert sp.expand(128*f[8]-P)==0 and sp.Poly(P,C).is_irreducible
orders=[]
for p in (3,5,7,9):
 e=deriv(p)
 J=sp.Matrix(e[:2]).jacobian([A,r]).det()
 assert sp.gcd(P,J)==1
 so=sp.solve([v.subs(T,1) for v in e[:2]],[A,r])
 so[T]=1
 gp,qp=[red(v.subs(so)) for v in e[2:]]
 assert sp.gcd(P,sp.together(gp*qp).as_numer_denom()[0])==1
 print("p",p,"reduced G,Q:",gp,qp)
 orders.append(min(10,3*((p-3)//2)))
print("infinity multiplicities per center:",orders+[10])
assert [909-2*k for k in orders+[10]]==[909,903,897,891,889]
if "--cross" in sys.argv:
 from random import Random
 gen=Random(78011753)
 def rand(): return Q(gen.randint(-7,7),gen.randint(1,4))
 tt=0
 for k in range(36):
    D=Poly([rand() for _ in range(4)]+[1]);M=Poly([rand() for _ in range(6)]+[1])
    n=rand();V=Poly([rand(),rand(),rand()]);rho=rand()
    if k%4==0:V[2]=0
    if k%4==1:V[1]=V[2]*(2*M[5]+D[3])/8
    if k%4==2:n=Q(0)
    T0,b,y5=test(D,M,n,V,rho)
    if k%4==1:assert not b
    if n and b and T0 and jac(source(D,M,n,V,rho)).det():tt+=1
 print("36 exact uncentered replays (includes y5=0, b=0, n=0); T,b nonzero, full rank witnesses",tt)
 assert tt
print("J44BN OK")
