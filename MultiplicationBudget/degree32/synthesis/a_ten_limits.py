"""Certified complex degrees and real end orientations for the moving slope."""
from a_ten_lines import *
from functools import lru_cache
from flint import fmpq

import sympy as sy
rows=system(False)
def lim(x,wt,fix):
 s0=lambda m:sum(i*j for i,j in zip(m,wt))
 w=max(map(s0,x.monoms()))
 return w,ctx.from_dict({m:n for m,n in x.to_dict().items() if s0(m)==w}).subs(fix)
def cf(x):
 xx=sy.symbols("X B Z V s q "+' '.join("y"+str(i) for i in range(4,17))+" t u "+' '.join("w"+str(i) for i in range(13,2,-1)))
 return sum(sy.Rational(str(i))*sy.prod(t**int(j) for j,t in zip(m,xx)) for m,i in x.to_dict().items())

X,B,Z,V,t0,u,qv=sy.symbols("X B Z V t u q")
def init(f,wt,fix):return cf(lim(f,wt,fix)[1])


import sympy as sp
from flint import fmpq_poly as P,fmpq as Q
def pp(g,y):
 return P([Q(str(t)) for t in sp.Poly(g,y,domain=sp.QQ).all_coeffs()[::-1]])
def sign(t):return 1 if t>0 else -1
def idx(g,v0):
 x,y=g,(g.derivative()*v0)%g
 r=0
 while y:
  if (x.degree()+y.degree())%2:
   r+=sign(x.leading_coefficient()*y.leading_coefficient())
  z=-(x%y)
  x,y=y,z/abs(z.leading_coefficient()) if z else z
 assert x.degree()==0
 return r
def ordinary():
 fs=[init(g,(2,3,4,5),{3:1,19:1}) for g in rows]
 gl=sp.groebner(fs[:3],X,B,Z,order='grevlex',domain=sp.QQ).fglm('lex')
 assert len(gl)==3
 pa,pb,pc=[f.as_expr() for f in gl.polys]
 g=pp(pc,Z)
 z=P([0,1])
 assert g.degree()==44 and not g%(z**4)
 assert (pa-X).free_symbols=={Z} and (pb-B).free_symbols=={Z}
 q1=pp(X-pa,Z);q2=pp(B-pb,Z)
 assert not q1[0] and not q2[0]
 def ev(f):
  out=P([])
  for (i,j,k),co in sp.Poly(f,X,B,Z,domain=sp.QQ).terms():
   out=(out+q1**i*q2**j*z**k*Q(str(co)))%g
  return out
 assert not any(ev(f) for f in fs[:3])
 pol=ev(fs[-1])
 j=ev(sp.Matrix(fs[:3]).jacobian([X,B,Z]).det())
 g=g//(z**4)
 assert g[0] and g.gcd(g.derivative()).degree()==0
 assert pol[0]==Q(-1,16)
 assert sp.Matrix(fs[:3]).jacobian([X,B,Z]).subs({X:0,B:0,Z:0}).rank()==2
 assert (idx(g,1),idx(g,j*pol),idx(g,j),idx(g,pol))==(4,4,0,0)
 print("Ordinary infinity: 40 simple and a length-four origin, signed sum 4.")
def small():
 fs=[init(g,(2,3,4,-12),{3:1}) for g in rows]
 first=[sp.cancel(fs[i]/B).subs(B,1) for i in (0,2)]
 gl=sp.groebner(first,X,Z,domain=sp.QQ)
 assert [g.LM().exponents for g in gl.polys]==[(1,0),(0,10)]
 pa,pb=[g.as_expr() for g in gl.polys]
 g=pp(pb,Z)
 assert not (X-pa).has(X) and g.gcd(g.derivative()).degree()==0
 def ev(f):return pp(gl.reduce(sp.expand(f.subs(B,1)))[1],Z)
 G=ev(fs[1]-sp.S(1)/8)
 I=ev(fs[3]-3*B/2*fs[1])
 jac=ev(sp.Matrix(fs[:3]).jacobian([X,B,Z]).det())
 assert (idx(g,1),idx(g,G),idx(g,I*jac),idx(g,G*I*jac))==(2,-2,-2,2)
 print("Small v: 10 directions, 40 simple centers, signed sum -4.")

def caxis():
 fs=[init(g,(0,0,1,-3),{3:1}) for g in rows]
 assert sp.expand(fs[0]-Z**2*(3*B-qv)/16)==0
 assert sp.expand(fs[1]-(Z**3+2)/16)==0
 assert sp.expand(fs[2].diff(X).subs(B,qv/3)+Z**2*qv/16)==0
 assert sp.rem(fs[3].subs(B,qv/3)-qv/24,Z**3+2,Z)==0
 assert sp.factor(sp.Matrix(fs[:3]).jacobian([X,B,Z]).det().subs(B,qv/3))==-9*Z**6*qv/4096
 print("The c axis: three roots, signed sum -1.")


def fixed():
 fs=[init(g,(2,3,4,0),{3:1}) for g in rows]
 gl=sp.groebner([f.subs(X,1) for f in fs[:3]],B,Z,domain=sp.QQ)
 assert len(gl)==2 and gl.polys[0].as_expr()==B
 poly=(4*Z-1)*(16*Z**2-56*Z+21)
 assert sp.expand(gl.polys[1].as_expr()-poly/64)==0
 assert list(sp.groebner([f.subs({X:0,Z:1}) for f in fs[:3]],B))==[1]
 assert fs[1].subs({X:0,Z:0})!=0
 assert sp.gcd(fs[0].diff(B).subs({X:1,B:0}),poly)==1
 f,g,h,i=[init(f,(1,0,2,1),{0:1}) for f in rows]
 assert sp.expand(g-V*poly/1024)==0
 assert sp.factor(sp.resultant(f.subs(V,0),h.subs(V,0),B))==-qv*(4*Z-1)**2*(48*Z**2-56*Z+35)/65536
 # Normalize the positive-infinity heads by factoring q, tau.
 sol=sp.solve([f,h],[B,V])
 J=sp.Matrix([f,g,h]).jacobian([B,Z,V]).det()
 pol=sp.factor((-V*J*i).subs(sol))
 assert sp.cancel(pol-pol.subs({t0:1,qv:1})*qv**4/t0**2)==0
 for z0 in sp.solve(16*Z**2-56*Z+21,Z):
    assert sp.sign(sp.simplify(pol.subs({t0:1,qv:1,Z:z0})))==1
 # At v small, z has the other two (nonreal) values.
 ex=48*Z**2-56*Z+35
 assert sp.discriminant(ex,Z)<0
 assert not sp.gcd(poly,ex).has(Z)
 assert not sp.gcd(f.diff(B).subs(V,0),ex).has(Z)
 b0=sp.solve(f.subs(V,0),B)[0]
 # I at fixed 1/a, B finite, v*a^6 = x0, use v=1 and rescale.
 i0=init(rows[-1],(1,0,2,-6),{0:1,3:1})
 i0=sp.cancel((i0-(3*B-qv)/16).subs(B,b0)
          - (3*b0-qv)/2*poly/1024)
 assert not sp.gcd(i0.as_numer_denom()[0],ex).has(Z)
 print("Fixed-v directions and both simple quadratic pairs checked.")

def scale(f,cap):
 def wt(m):return int(m[0]+2*m[2]+m[3])
 assert max(map(wt,f.monoms()))<=cap
 return ctx.from_dict({(cap-wt(m),*m[1:]):n for m,n in f.to_dict().items()})
K11,K12,K13,K15=system(False)
K12=(K12-one/8)//v
K15=(K15-(3*b-q)/16)//v
F,G,H,I=[scale(k,n) for k,n in zip((K11,K12,K13,K15),(4,6,5,6))]
def take(f,i,n=0):
 return ctx.from_dict({m:u for m,u in f.to_dict().items() if m[i]==n}).subs({i:1})
def scale2(g,k):
 def wt(m):return int(m[0]+m[1]+2*m[2]+2*m[3])
 assert max(map(wt,g.monoms()))<=k
 return ctx.from_dict({(k-wt(m),*m[1:]):u for m,u in g.to_dict().items()})
E1,E2,E3,E4=[scale2(g,k) for g,k in zip((K11,K12,K13,K15),(5,6,6,7))]
def jet(n,F,G,H,I):
 b0=-2*v*R[0]
 c0=one/4
 args=list(ctx.gens())
 args[0]=0*one;args[1]=b0;args[2]=c0
 mat=[f.derivative(j).compose(*args) for f in (F,G) for j in (1,2)]
 x,y,z,w=mat
 assert not z and x==w==fmpq(1,32)
 invx=one/fmpq(str(x));invw=one/fmpq(str(w))
 data=[]
 for f in [F,G,H,I]:
  ds={}
  for m,a1 in f.to_dict().items():
   ds.setdefault(tuple(map(int,m[:3])),{})[(0,0,0,*m[3:])]=a1
  data.append([(k,ctx.from_dict(d1)) for k,d1 in ds.items()])
 B=[b0]+[0*one]*n
 C=[c0]+[0*one]*n
 @lru_cache(None)
 def power(i,j,h):
  if i==j==0:return one if h==0 else 0*one
  if i:return sum((B[r]*power(i-1,j,h-r) for r in range(h+1)),0*one)
  return sum((C[r]*power(i,j-1,h-r) for r in range(h+1)),0*one)
 def coeff(k,h):
  return sum((f*power(i,j,h-n0) for (n0,i,j),f in data[k] if n0<=h),0*one)
 hs=[];gs=[]
 for i in range(0,n+1):
  C[i]-=coeff(1,i)*invw
  power.cache_clear()
  B[i]-=coeff(0,i)*invx
  power.cache_clear()
  assert not coeff(0,i) and not coeff(1,i)
  hs.append(coeff(2,i));gs.append(coeff(3,i))
 return B,C,hs,gs

def axes():
 hh=[one]
 for i in range(1,12):
    hh.append((S[i]-4*v*R[i-1]-sum(hh[j]*hh[i-j] for j in range(1,i)))/2)
 A=-2*hh[9].subs({3:0})
 bs,cs,hs,gs=jet(3,F,G,H,I)
 assert not any(hs[:3]+gs[:3])
 assert hs[3]==-A/8 and gs[3]==A/16
 # The H and I derivatives along F=0 vanish to order >=2 on G=0, scaled v=0.
 for g0 in (H,I):
    num=F.derivative(1)*g0.derivative(2)-F.derivative(2)*g0.derivative(1)
    ar=list(ctx.gens())
    ar[1]=bs[0]+a*bs[1]
    ar[2]=cs[0]+a*cs[1]
    dr=num.compose(*ar).subs({3:0})
    assert not take(dr,0) and not take(dr,0,1)
 f0,h1=[take(ff.subs({3:0}),0) for ff in (F,H)]
 u0=h1.subs({1:0})*f0.derivative(1)-h1.derivative(1)*f0.subs({1:0})
 assert u0.derivative(2).derivative(2).subs({2:fmpq(1,4)})/2==-3*q/512
 bs,cs,hs,gs=jet(5,E1,E2,E3,E4)
 assert not any(hs[:4]+gs[:4])
 assert hs[4]==-gs[4]*2==hh[9]/4
 assert gs[5]+hs[5]/2==(hh[11]-2*v*R[0]*hh[10])/4-(v**2*R[0]**2+v*R[1])*hh[9]/2
 print("Cusp and the 18 exceptional sheets, all symbolic pivot and order checks passed.")


if __name__=="__main__":
 fixed()
 axes()
 small()
 caxis()
 ordinary()
 assert 11*12*13-12*(3+3+9)==24*64
 assert 40+3+12+9==44+2+18==64
 assert (40*9+24*8+44*8+2*20)==236*4
 assert (4+2)-(-4-1-1)==2*6
