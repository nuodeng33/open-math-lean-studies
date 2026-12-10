#!/usr/bin/env python3
"""Original two-jet certificate for the two bounded b-only mixed supports."""
from pathlib import Path
from math import prod
from sympy import Poly, expand, symbols, Rational, factorint
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
here=Path(__file__).resolve().parent
s=(here/'outer-beta3-exact-high-weights.py').read_text()
exec(s[:s.index('for n,expr in H.items():')])

A,B,C,P,R,L,K,I,J,V,E,S,X=symbols('aa hh H0 PP RR LL KK II JJ VV BB SS XX')
principal=(P,R,L,K,I,J,V,t,q,S,X)
def convert(ex,ey,deg):
    assert ey>=deg[1] and (ey-deg[1])%2==0
    iy=(ey-deg[1])//2
    ix=ex-deg[0]+iy
    assert ix>=0 and ix%2==0
    return ix//2,iy

def highjets(kind):
    a,h,l,k=(A,C*B,A*L,B) if kind=='k' else (C*A,B,A,B*K)
    subs={d[2]:a,d[3]:h,d[4]:P,d[6]:l,d[7]:k,d[8]:R,d[9]:A*B*(3+V),
          d[10]:A*I,d[11]:B*J,d[12]:E}
    out={}
    for n,deg in [(17,(0,1)),(18,(1,0)),(23,(1,1)),(19,(1,1)),(15,(1,1))]:
        z=Poly(H[n].subs(d[5],D7exact).subs({Y[j]:0 for j in range(2,13)}).subs(subs),
               A,B,*principal[:-2])
        val=0
        for (ex,ey,*cc),coef in z.terms():
            ix,iy=convert(ex,ey,deg)
            if ix+iy+sum(cc)>2:continue
            val+=coef*X**ix*S**iy*prod(v**j for v,j in zip(principal[:-2],cc))
        out[n]=expand(val)
    return out

def lowjets(kind):
    Q,*z=ring('a,b,c,p,r,l,k,i,j,v,E',QQ)
    a,h,c,p,r,l,k,i,j,v,b=z
    aa,hh,ll,kk=(a,c*h,a*l,h) if kind=='k' else (c*a,h,a,h*k)
    B0,x=ring('x',Q)
    D=x**12+aa*x**10+hh*x**9+p*x**8-2*aa*hh*x**7+ll*x**6+kk*x**5+r*x**4+a*h*(3+v)*x**3+a*i*x**2+h*j*x+b
    rem=(x**32).rem(D)
    rows=[(5,(0,1),2*hh),(6,(1,0),2*aa),(11,(1,1),0),(7,(1,1),0),(3,(1,1),-10*aa*hh)]
    out={}
    for n,deg,co in rows:
        z=rem.get((n,),Q.zero)+co*rem.get((8,),Q.zero)
        val=0
        for (ex,ey,ec,*rr,eb),coef in z.items():
            ix,iy=convert(ex,ey,deg)
            if ix+iy+sum(rr)>2:continue
            val+=Rational(str(coef))*X**ix*S**iy*C**ec*E**eb*prod(u**j for u,j in zip((P,R,L,K,I,J,V),rr))
        out[n]=expand(val)
    return out

def homogeneous(z, degree):
    return expand(sum(c*prod(t**k for t,k in zip(principal,idx))
                      for idx,c in Poly(z,*principal).terms() if sum(idx)==degree))
def lin(z):return homogeneous(z,1)
def same(a,b):assert expand(a-b)==0,(a,b)

M=highjets('k');N=lowjets('k')
same(lin(M[17]),3*t);same(lin(M[18]),-3*S)
same(lin(N[5]),-6*E*R)
same(lin(N[3]),E*(3*C*S-4*I-6*R))
same(lin(M[19]),-6*C**2*S-6*L-12*P-2*X)
same(lin(N[7]),E*(6*C*C*S-4*C*I+24*C*R-4*J-6*L+10*X))
same(lin(N[11]-E*M[23]),80*E*C*q-S)
for n in M: assert homogeneous(M[n],0)==0
for n in N: assert homogeneous(N[n],0)==0
s={S:0,R:0,I:0,t:0,L:-2*P-X/3,J:3*P+3*X,V:-24*C*P+21*C*X}
same(homogeneous(M[18],2).subs(s,simultaneous=True),0)
same(lin(M[15]-4*M[17]),-12*C*S)
same(homogeneous(M[15]-4*M[17],2).subs(s,simultaneous=True),
     4*(30*P**2-50*P*X-60*P*q-3*X**2+50*X*q+40*q**2))
assert 50**2+4*30*3==4*715 and factorint(715)=={5:1,11:1,13:1}
print('K-unit original angular quadratic and square class 715 (H unit); pure gradient case square class -3',flush=True)

M=highjets('l');N=lowjets('l')
same(lin(M[17]),-15*X);same(lin(M[18]),-15*C*X+3*t)
same(lin(N[6]),E*(3*C*X-6*R))
same(lin(N[3]),E*(48*C*X-4*J-6*R))
same(lin(M[19]),18*C**2*X-6*K-12*P)
same(lin(N[7]),E*(-42*C**2*X-4*C*J+24*C*R-4*I-6*K))
same(lin(N[11]-E*M[23]),80*E*C*q-5*X)
for n in M: assert homogeneous(M[n],0)==0
for n in N: assert homogeneous(N[n],0)==0
s={X:0,R:0,J:0,t:0,K:-2*P,I:3*P,V:-24*C*P-2*S}
Z=M[15]-4*M[18]+4*C*M[17]
same(lin(Z),0)
same(homogeneous(Z,2).subs(s,simultaneous=True),40*(3*P**2-6*P*q+4*q**2))
print('L-unit original angular quadratic gives -3 or the pure kappa leading case',flush=True)
print('MF25_BOUNDED_B_ONLY_ALTERNATING_JETS_531_OK',flush=True)
