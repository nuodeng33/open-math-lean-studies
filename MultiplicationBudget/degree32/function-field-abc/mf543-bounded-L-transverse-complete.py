#!/usr/bin/env python3
"""Regrade the original L chart around its pure-kappa curve."""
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
F2,F3,F5=symbols("F2 F3 F5")
def convert(ex,ey,deg):
    assert ey>=deg[1] and (ey-deg[1])%2==0
    iy=(ey-deg[1])//2
    ix=ex-deg[0]+iy
    assert ix>=0 and ix%2==0
    return ix//2,iy

def highjets(kind):
    a,h,l,k=(A,C*B,A*L,B) if kind=='k' else (C*A,B,A,B*K)
    subs={d[2]:a,d[3]:h,d[4]:P,d[6]:l,d[7]:k,d[8]:R,d[9]:A*B*(3-F3+V),
          d[10]:A*I,d[11]:B*J,d[12]:E}
    out={}
    for n,deg in [(17,(0,1)),(18,(1,0)),(23,(1,1)),(19,(1,1)),(15,(1,1))]:
        z=Poly(H[n].subs(d[5],D7exact).subs({Y[j]:{2:A*F2,3:B*F3,5:A*B*F5}.get(j,0) for j in range(2,13)}).subs(subs),
               A,B,*principal[:-2])
        val=0
        for (ex,ey,*cc),coef in z.terms():
            ix,iy=convert(ex,ey,deg)
            if ix+sum(cc)>2:continue
            val+=coef*X**ix*S**iy*prod(v**j for v,j in zip(principal[:-2],cc))
        out[n]=expand(val)
    return out

def lowjets(kind):
    Q,*z=ring('a,b,c,p,r,l,k,i,j,v,E,AA,UU,FF',QQ)
    a,h,c,p,r,l,k,i,j,v,b,Aar,Uur,Ffr=z
    aa,hh,ll,kk=(a,c*h,a*l,h) if kind=='k' else (c*a,h,a,h*k)
    B0,x=ring('x',Q)
    D=x**12+aa*x**10+hh*x**9+p*x**8+(a*h*(Ffr/3 -2*c+Aar+c*Uur-2*Aar*Uur/3))*x**7+ll*x**6+kk*x**5+r*x**4+a*h*(3-Uur+v)*x**3+a*i*x**2+h*j*x+b
    rem=(x**32+a*Aar*x**30+h*Uur*x**29+a*h*Ffr*x**27).rem(D)
    rows=[(9,(0,1),0),(10,(1,0),0),(5,(0,1),2*hh-h*Uur),(6,(1,0),2*aa-a*Aar),(11,(1,1),0),(7,(1,1),0),(3,(1,1),-10*aa*hh+4*aa*h*Uur+4*hh*a*Aar-Rational(4,3)*a*h*Aar*Uur-a*h*Ffr/3)]
    out={}
    for n,deg,co in rows:
        z=rem.get((n,),Q.zero)+co*rem.get((8,),Q.zero)
        val=0
        for (ex,ey,ec,*mid,eb,af,uf,ff),coef in z.items():
            ix,iy=convert(ex,ey,deg)
            if ix+sum(mid)>2:continue
            val+=Rational(str(coef))*X**ix*S**iy*C**ec*E**eb*F2**af*F3**uf*F5**ff*prod(u**j for u,j in zip((P,R,L,K,I,J,V),mid))
        out[n]=expand(val)
    return out

def homogeneous(z, degree):
    return expand(sum(c*prod(t**k for t,k in zip(principal,idx))
                      for idx,c in Poly(z,*principal).terms() if sum(idx)==degree))
def lin(z):return homogeneous(z,1)
def same(a,b):assert expand(a-b)==0,(a,b)



G=principal[:-2]+(X,)
zero=dict.fromkeys(G,0)
res0=dict.fromkeys((S,F2,F3,F5),0)
shift=S*(3*F3-4)/2
def jet(z,k):
    return expand(sum(c*prod(v**i for v,i in zip(G,idx)) for idx,c in Poly(z,*G).terms() if sum(idx)==k))
H0={n:expand(g.subs(V,V+shift)) for n,g in highjets('l').items()}
R0={n:expand(g.subs(V,V+shift)) for n,g in lowjets('l').items()}
assert all(jet(g,0)==0 for g in list(H0.values())+list(R0.values()))
a,b,c=(jet(H0[n],1).coeff(X) for n in (17,18,15))
dt,et=(jet(H0[n],1).coeff(t) for n in (18,15))
same(jet(H0[17],1),a*X);same(jet(H0[18],1),b*X+dt*t);same(jet(H0[15],1),c*X+et*t)
for term,w in [(a,-15),(b,-15*C),(c,0),(dt,3),(et,12)]:
    same(term.subs(res0),w)
# Exact linear cancellation, even if frozen and kappa are earlier than transverse order.
same(a*dt*jet(H0[15],1)-a*et*jet(H0[18],1)+(et*b-dt*c)*jet(H0[17],1),0)
same(jet(R0[6],1).subs(res0),E*(3*C*X-6*R))
same(jet(R0[3],1).subs(res0),E*(48*C*X-4*J-6*R))
same(jet(H0[19],1).subs(res0),18*C**2*X-6*K-12*P)
same(jet(R0[7],1).subs(res0),E*(-42*C**2*X-4*C*J+24*C*R-4*I-6*K))
same(jet(R0[11]-E*H0[23],1).subs(res0),80*E*C*q-5*X)
same(jet(H0[23],1).subs(res0).subs({X:0,K:-2*P}),2*V+48*C*P-80*C*q)
fix={X:0,t:0,R:0,J:0,K:-2*P,I:3*P,V:-24*C*P}
same(jet(H0[15]-4*H0[18]+4*C*H0[17],2).subs(res0).subs(fix,simultaneous=True),40*(3*(P-q)**2+q**2))
print('exact transverse baselines, linear cancellation and quadratic verified',flush=True)

# Direct late-frozen low contributions to normalized, corrected remainder rows.
Q,*z=ring('a,b,c,p,r,k,i,j,v,E,AA,UU,FF',QQ)
a,h,c,p,r,k,i,j,v,b,Aar,Uur,Ffr=z
D5=a*h*(Ffr/3-2*c+Aar+c*Uur-2*Aar*Uur/3)
c5=6*c*a*h-2*c*a*h*Uur-2*a*h*Aar-2*D5+a*h*Ffr
Kx,x=ring('x',Q)
D=x**12+c*a*x**10+h*x**9+p*x**8+D5*x**7+a*x**6+h*k*x**5+r*x**4+a*h*(3-Uur+v)*x**3+a*i*x**2+h*j*x+b
rows=[(6,(1,0),2*c*a-a*Aar),(3,(1,1),-c5),(7,(1,1),Q.zero),(11,(1,1),Q.zero)]
for j in (4,6,7,8,9,10,11,12):
    scl={0:Q.one,1:a*h,2:a,3:h}[j%4]
    rem=(scl*x**(32-j)).rem(D)
    for n,de,co in rows:
        out=rem.get((n,),Q.zero)+co*rem.get((8,),Q.zero)
        for ex,ey,*_ in out:
            convert(ex,ey,de)
    print('late low normalized target',j,flush=True)

F={j:symbols('F'+str(j)) for j in range(2,13)}
U,W,Z=(F[j] for j in (2,3,5))
lb={4:4,6:4,7:4,8:8,9:4,10:8,11:8,12:12}
freeze={Y[j]:(A if j%4==2 else B if j%4==3 else A*B if j%4==1 else 1)*F[j] for j in F}
subst={d[2]:C*A,d[3]:B,d[4]:P,d[6]:A,d[7]:B*K,d[8]:R,d[9]:A*B*(3-W+V),d[10]:A*I,d[11]:B*J,d[12]:E}
for n,deg in [(17,(0,1)),(18,(1,0)),(23,(1,1)),(19,(1,1)),(15,(1,1))]:
 z=Poly(H[n].subs(d[5],D7exact).subs(subst).subs(freeze),A,B,*principal[:-2],*F.values())
 low={}
 for (ex,ey,*idx),co in z.terms():
  ix,iy=convert(ex,ey,deg)
  dr,fr=idx[:9],idx[9:]
  wt=sum(lb[j]*v for j,v in zip(F,fr) if j in lb)
  if not wt: continue
  v=principal.index(V)
  if ix+sum(dr)-dr[v]:continue
  mon=co*S**iy*(S*(3*W-4)/2)**dr[v]*prod(f**j for f,j in zip(F.values(),fr))
  low[wt]=low.get(wt,0)+mon
 if n in (17,18,15):
  assert all(expand(v)==0 for w,v in low.items() if w<8),(n,low)
 else:
  assert all(expand(v)==0 for w,v in low.items() if w<4),(n,low)
 print('pure late-frozen bound high',n,flush=True)

print('MF25_L_KAPPA_TRANSVERSE_CLOSE_543_OK',flush=True)
