"""Off the two strict small-K lines. All computations in characteristic zero."""
from a_quadratic_line import *
for j in (w,R):
 gb=sy.groebner([poly(pp) for pp in k0[:6]]+[t*j-1],t,u,w,g,R,l,order='grevlex',domain=sy.QQ)
 assert list(gb)==[1]
f=poly(k0[1]).subs(w,0)
b=2*l+u-1
mat=sy.Matrix([linear(ke[i]) for i in (0,2,3,4,5,6)]).jacobian([w,R,Q,S])
def minors(matrix):
 return [matrix[list(idx),:].det(method='domain-ge') for idx in combinations(range(5),4)]
gb=sy.groebner([f.subs(u,0),*minors(mat.subs(u,0))],g,l,domain=sy.QQ)
assert list(gb)==[g**2,l-sy.Rational(1,2)]
gp=sy.solve(f,g)[0]
assert sy.factor(sy.gcd_list(minors(mat.subs(g,gp).subs(u,-1))))==8*(l-1)**7
mm=mat.subs(g,gp)
for i,div in enumerate([u**2,u,u,b,b,b]):
 mm[i,:]=mm[i,:].applyfunc(lambda z:sy.cancel(z*u**2/div))
ps=[]
for idx in combinations(range(5),4):
 pol=sy.cancel(mm[list(idx),:].det(method='domain-ge')/u/(b if idx[2]==2 else 1))
 assert sy.denom(pol)==1
 ps.append(pol)

R1=sy.resultant(ps[0],ps[1],l)
R2=sy.resultant(ps[0],ps[2],l)
gcd=sy.gcd(R1,R2,u)
N=sy.factor_list(gcd,u)[1][-1][0]
assert sy.degree(N,u)==31 and sy.cancel(gcd/N-u**19*(u+1)**50/528958107648000)==0
assert sy.gcd(N,N.diff(u),u)==1
for m0 in ps[:2]:
 assert sy.gcd(N,sy.Poly(m0,l).LC(),u)==1
ss=sy.subresultants(ps[0],ps[1],l)
assert sy.degree(ss[-2],l)==1
den,num=sy.Poly(ss[-2],l).all_coeffs()

from flint import fmpq_poly,fmpq
from functools import lru_cache
from a_ray_index import eval1,sign
def aspoly(e):return fmpq_poly([fmpq(str(j)) for j in reversed(sy.Poly(e,u).all_coeffs())])
def expr(p):return sum(sy.Rational(str(b))*u**i for i,b in enumerate(p))
P=aspoly(N)
def inv(v):
 h,a,b=v.xgcd(P)
 assert h==1
 return a%P
r0=-aspoly(num)*inv(aspoly(den))%P
def red(e):
 a=fmpq_poly()
 for j in sy.Poly(e,l).all_coeffs():a=(a*r0+aspoly(j))%P
 return a
def norm(M):return [[red(y0) for y0 in row] for row in M.tolist()]
def det(mat):
 @lru_cache(None)
 def go(cols):
  if not cols:return fmpq_poly([1])
  return sum(((-1)**i*mat[len(mat)-len(cols)][j]*go(cols[:i]+cols[i+1:]) for i,j in enumerate(cols)),fmpq_poly())%P
 return go(tuple(range(len(mat))))
M=norm(mm)
def sol(j):
 return det([[row[i if i!=j else 3] for i in range(3)] for row in M[:3]])
V0=[-sol(j)*inv(sol(-1))%P for j in range(3)]+[fmpq_poly([1])]
def mv(M):return [sum((a*b for a,b in zip(row,V0)),fmpq_poly())%P for row in M]
vv=mv(M)
assert not any(vv[:5]) and not any(red(k) for k in ps)
du,dl=[mv(norm(mm[:5,:].diff(z))) for z in (u,l)]
de=det([row[:3]+[du[i],dl[i]] for i,row in enumerate(M[:5])])
ys=[red(u),red(b),r0,*V0[:3],vv[-1],de]
assert all(P.gcd(y0).degree()==0 for y0 in ys)
ys=[sy.Poly(expr(y0),u) for y0 in ys]

tab=[]
for I,k in sy.Poly(N,u).intervals(eps=sy.Rational(1,10**120)):
 assert k==1
 tab.append([sign(eval1(yy,I)) for yy in ys])
assert tab==[[1,1,1,1,1,1,-1,-1],[1,-1,-1,-1,1,1,-1,1],[1,1,-1,1,1,-1,-1,-1]]
print("31 quadratic centers; 3 real, full rank and a common negative sign.")


def quadratic_source():
 import sympy as sp
 S,b,U,W,L,G,R,Q,r,tau=sp.symbols('S b U W L G R Q rho tau')
 k=r**14*tau/(S*R)
 coords=sp.Matrix([k/r**8,k*U/r**14,k*r**3*S*W/r**15,k*L/r**12,k*k*G/r**24,S*(1-Q)/4,1/r**2])
 src=sp.factor(coords.jacobian([W,R,Q,U,L,G,r]).det())
 # rows 0,1,2,3,4,5,6; eliminate row 1 col 5, positive, pivot 2U
 fac=sp.factor(src*r**344/k**26/(r**3*S)**6*U**8/b**3*coords[0]**12*coords[1])
 assert fac==R**6*S**3*U**9*r**45/(2*b**3*tau**7)

from a_linear_small import pole as reciprocal, check as oldcheck
from a_shift_high import ctx,zero,one
import sympy as sp
def jets():
    n=4
    terms=[]
    for vv in reciprocal:
        vv=vv.subs({j:0 for j in range(7,34)})
        st={}
        for mm,cc in vv.to_dict().items():
            d=mm[4]+mm[3]+2*mm[6]+17*mm[0]+sum(mm[k]*(23-k) for k in range(7,22))+sum(mm[k]*(34-k) for k in range(22,34))
            if d>n:
                continue
            assert mm[0]==0
            key=((mm[1],mm[2],sum(mm[22:])),d)
            xx=tuple(0 if k in (1,2,34) else v0 for k,v0 in enumerate(mm))
            st.setdefault(key,{})[xx]=st.setdefault(key,{}).get(xx,0)+cc
        terms.append([(k,d,ctx.from_dict(dd)) for (k,d),dd in st.items()])
    vals=[[vv]+[zero]*n for vv in (zero,zero,4*one)]

    @lru_cache(None)
    def power(m,d):
        if not any(m):
            return zero if d else one
        i=next(j for j,h in enumerate(m) if h)
        ex=tuple(v0-int(j==i) for j,v0 in enumerate(m))
        return sum((vals[i][k]*power(ex,d-k) for k in range(d+1)),zero)

    def coef(i,d):
        return sum((pp*power(ex,d-d0) for ex,d0,pp in terms[i] if d0<=d),zero)

    for d in range(1,n+1):
        ys=[coef(i,d) for i in range(1,4)]
        vals[0][d],vals[1][d],vals[2][d]=-ys[0]/2,-ys[1]/2,ys[2]
        power.cache_clear()
        assert not any(coef(i,d) for i in range(1,4))


    l,g,a=ctx.gen(3),ctx.gen(4),ctx.gen(6)
    assert not any(coef(0,i) for i in range(4))
    assert coef(0,4)==28*l**3*g-9*l**2*g**2+12*l**2*a-24*l*g*a+g**4/8+5*g**2*a/2+10*a**2
    assert vals[0][3]==3*l**2*g-g**3/8-5*g*a/2
    assert vals[1][1]==-g/2


def polar_sign():
 import sympy as sp
 D,z,r,tau,U,W,L,s,a,y=sp.symbols("D z r tau U W L s a y")
 a0=(2*D**2-15*D+sp.Rational(9,2))/4
 N=16*D**2+72*D-23
 H=28*D**3-9*D**2+12*D**2*a0-24*D*a0+sp.Rational(1,8)+sp.Rational(5,2)*a0+10*a0**2
 u=3*D**2-sp.Rational(1,8)-sp.Rational(5,2)*a0
 v=88*D**2-28*D-1-68*a0
 from a_ray_index import sign,eval1
 for f,expected in zip([H,u,v,N.diff(D),a0],[[1,-1],[-1,1],[1,-1],[-1,1],[1,1]]):
  f=sp.rem(f,N,D)
  assert [sign(eval1(sp.Poly(f,D),I)) for I,k in sp.Poly(N,D).intervals(eps=sp.Rational(1,10**16))]==expected
 rho=s**4*z
 k=rho**17*tau/r
 coords=sp.Matrix([k/rho**8,k*U/rho**14,k*W/rho**15,k*s*D/rho**12,k**2/s/rho**24,1/rho**3,s**2*a/rho**2])
 src=sp.factor(coords.jacobian([U,W,r,z,a,D,s]).det())
 # rows 1,2,3,0,4,5,7, pivot -4, determinant -4N', H0 slope 4y, last -48v/s
 fac=sp.factor(-src*rho**345/k**26*s**(3+6-4-9)*coords[0]**12*coords[2])
 assert fac==3*W*r**6*s**145*z**36/tau**7


quadratic_source()
oldcheck()
jets()
polar_sign()
print("Both reciprocal-G centers, exact order and opposite signs checked.")
