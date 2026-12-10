#!/usr/bin/env python3
"""Exact first and second jets with both alternating supports vanishing."""
from pathlib import Path
from sympy import *
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
s=Path(__file__).resolve().with_name('outer-beta3-exact-high-weights.py').read_text()
exec(s[:s.index('for n,expr in H.items():')])
A,Hh,L,K,I,J,V,W,Pp,Rr,Bb,X,S0,Ft,Uu=symbols('aa hh LL KK II JJ VV WW PP RR BB XX SS TT UU')
Dsub={d[2]:A,d[3]:Hh,d[4]:Pp,d[5]:-2*A*Hh,d[6]:A*L,d[7]:Hh*K,d[8]:Rr,d[9]:A*Hh*V,d[10]:A*I,d[11]:Hh*J,d[12]:Bb}
Hy={j:0 for j in ()}
Fy={Y[j]:0 for j in range(2,13)}
def jet(z,deg,stage):
    basis=(Pp,Rr,L,K,I,J,V,q, W)
    z=Poly(z,*((A,Hh)+basis))
    out=0
    for idx,co in z.terms():
        ix,iy=idx[:2]
        if iy<deg[1] or (iy-deg[1])%2:
            raise Exception(('h',idx,deg))
        iy=(iy-deg[1])//2
        ix=ix-deg[0]+iy
        if ix<0 or ix%2:
            raise Exception(('a',idx,deg))
        ix//=2
        if ix+iy+sum(idx[2:])>stage:continue
        co*=X**ix*S0**iy
        for w,j in zip(basis,idx[2:]):co*=w**j
        out+=co
    return expand(out)
U,Z,T=symbols('F2 F3 F5')
Fs={Y[j]:{2:A*U,3:Hh*Z,5:A*Hh*T}.get(j,0) for j in range(2,13)}
Ds={k:v for k,v in Dsub.items() if k!=d[5]}
Gs={}
vars0=(Pp,Rr,L,K,I,J,V,q,W,X,S0)
res0=dict.fromkeys((v for v in vars0 if v!=V),0)
for n,deg in [(17,(0,1)),(18,(1,0)),(15,(1,1)),(23,(1,1)),(19,(1,1))]:
  Gs[n]=jet(H[n].subs(d[5],D7exact).subs(Ds).subs(Fs).subs(t,W),deg,2)
v0=solve(Gs[23].subs(res0),V)[0]
assert v0==0
Ls={}
for n,g in Gs.items():
  z=expand(g.subs(V,V+v0))
  d0=z.subs(dict.fromkeys(vars0,0))
  ds=expand(sum(v*z.diff(v).subs(dict.fromkeys(vars0,0)) for v in vars0))
  assert d0==0
  if n!=23: assert ds==0
  print('H',n,'exact frozen baseline and linear certified',flush=True)
R,*Zz=ring('aa,hh,LL,KK,II,JJ,VV,PP,RR,BB,F2,F3,F5',QQ)
ar,hr,lr,kr,ir,jr,vr,pr,rr,br,f2,f3,f5=Zz
Pc,Xr=ring('x',R)
y2,y3,y5=ar*f2,hr*f3,ar*hr*f5
d5=(y5-6*ar*hr+3*hr*y2+3*ar*y3-2*y2*y3)/3
c5=6*ar*hr-2*ar*y3-2*hr*y2-2*d5+y5
DR=Xr**12+ar*Xr**10+hr*Xr**9+pr*Xr**8+d5*Xr**7+ar*lr*Xr**6+hr*kr*Xr**5+rr*Xr**4+ar*hr*vr*Xr**3+ar*ir*Xr**2+hr*jr*Xr+br
Yrem=(Xr**32+y2*Xr**30+y3*Xr**29+y5*Xr**27).rem(DR)
for n,deg,co in [(5,(0,1),2*hr-y3),(6,(1,0),2*ar-y2),(11,(1,1),0),(7,(1,1),0),(3,(1,1),-c5),(9,(0,1),0),(10,(1,0),0)]:
    out=0
    z=Yrem.get((n,),R.zero)+co*Yrem.get((8,),R.zero)
    for (i,j,*dr,bb,uf,zf,tf),val in z.items():
        assert j>=deg[1] and (j-deg[1])%2==0
        iy=(j-deg[1])//2
        ix=i-deg[0]+iy
        assert ix>=0 and ix%2==0
        ix//=2
        if ix+iy+sum(dr)>2:continue
        coef=Rational(str(val))*X**ix*S0**iy*Bb**bb*U**uf*Z**zf*T**tf
        out+=coef*prod(w**k for w,k in zip((L,K,I,J,V,Pp,Rr),dr))
    z=expand(out.subs(V,V+v0))
    d0=z.subs(dict.fromkeys(vars0,0))
    ds=expand(sum(v*z.diff(v).subs(dict.fromkeys(vars0,0)) for v in vars0))
    Ls[n]=z
    assert d0==0
    if n in (5,6,3): assert ds==0
    print('R',n,'exact frozen baseline and linear certified',flush=True)
basis=(Pp,Rr,L,K,I,J,V,q,W)
F={j:symbols('F'+str(j)) for j in range(2,13)}
lb={4:4,6:4,7:4,8:8,9:4,10:8,11:8,12:12}
fs={Y[j]:(A if j%4==2 else Hh if j%4==3 else A*Hh if j%4==1 else 1)*F[j] for j in F}
def convert(i,j,deg):
    assert j>=deg[1] and (j-deg[1])%2==0
    iy=(j-deg[1])//2
    ix=i-deg[0]+iy
    assert ix>=0 and ix%2==0
    return ix//2,iy
for n,deg in [(17,(0,1)),(18,(1,0)),(15,(1,1)),(23,(1,1)),(19,(1,1))]:
    G=Poly(H[n].subs(d[5],D7exact).subs(Ds).subs(fs).subs(t,W),A,Hh,*basis,*F.values())
    arr=[]
    for (i,j,*idx),co in G.terms():
        ix,iy=convert(i,j,deg)
        dr,fr=idx[:len(basis)],idx[len(basis):]
        wt=sum(lb[j]*v for j,v in zip(F,fr) if j in lb)
        if wt and ix+iy+sum(dr)==0:arr.append((wt,co*prod(z**p for z,p in zip(F.values(),fr))))
    if n!=23: assert all(w>=8 for w,z in arr),(n,arr)
    print('late frozen high bound',n,flush=True)
# Reconstruct direct late target terms in unit-divisor remainder separately.
R,*Zz=ring('aa,hh,LL,KK,II,JJ,VV,PP,RR,BB,F2,F3,F5',QQ)
ar,hr,lr,kr,ir,jr,vr,pr,rr,br,f2,f3,f5=Zz
Pc,Xr=ring('x',R)
y2,y3,y5=ar*f2,hr*f3,ar*hr*f5
d5=(y5-6*ar*hr+3*hr*y2+3*ar*y3-2*y2*y3)/3
c5=6*ar*hr-2*ar*y3-2*hr*y2-2*d5+y5
DR=Xr**12+ar*Xr**10+hr*Xr**9+pr*Xr**8+d5*Xr**7+ar*lr*Xr**6+hr*kr*Xr**5+rr*Xr**4+ar*hr*vr*Xr**3+ar*ir*Xr**2+hr*jr*Xr+br
for j in lb:
    sc={0:R.one,1:ar*hr,2:ar,3:hr}[j%4]
    ym=(sc*Xr**(32-j)).rem(DR)
    for n,deg,co in [(5,(0,1),2*hr-y3),(6,(1,0),2*ar-y2),(11,(1,1),0),(7,(1,1),0),(3,(1,1),-c5),(9,(0,1),0),(10,(1,0),0)]:
        arr=[]
        for (i,k,*dr,bb,uf,zf,tf),val in (ym.get((n,),R.zero)+co*ym.get((8,),R.zero)).items():
            ix,iy=convert(i,k,deg)
            if ix+iy+sum(dr)==0:arr.append(val)
        if n in (5,6,3): assert not arr or lb[j]>=8,(n,j,arr)
    print('late frozen low bound',j,flush=True)

def same(x,y): assert expand(x-y)==0,(x,y)
def degree_j(z,n):
    z=z.subs({U:0,Z:0,T:0})
    return expand(sum(co*prod(w**i for w,i in zip(vars0,idx)) for idx,co in Poly(z,*vars0).terms() if sum(idx)==n))
same(degree_j(Ls[9],1),2*Bb*(J-3*Rr))
same(degree_j(Ls[10],1),2*Bb*(I-3*Rr))
same(degree_j(Ls[7],1),-4*Bb*(I+J-6*Rr))
same(degree_j(Ls[11]-Bb*Gs[23],1),80*Bb*q)
vr0=3*K+3*L-18*Pp-2*S0+22*X
same(degree_j(Gs[23],1).subs({q:0,V:vr0}),0)
fixed={q:0,I:3*Rr,J:3*Rr,V:vr0}
same(degree_j(Gs[17],2).subs(fixed),3*W*(K+2*Pp-3*X))
same(degree_j(Gs[18],2).subs(fixed),3*W*(L+2*Pp+S0+X/3))
same(degree_j(Ls[5],2).subs(fixed),6*Bb*Rr*(3*X-2*Pp-K))
same(degree_j(Ls[6],2).subs(fixed),-6*Bb*Rr*(2*Pp+X/3+S0+L))
kl={K:3*X-2*Pp,L:-2*Pp-S0-X/3}
same(degree_j(Gs[15],2).subs(fixed).subs(kl),-20*W*(6*Pp+S0-5*X))
same(degree_j(Ls[3],2).subs(fixed).subs(kl),40*Bb*Rr*(6*Pp+S0-5*X))
same(degree_j(Gs[19],2).subs(fixed).subs(kl).subs(Pp,(5*X-S0)/6),
    -2*(5*S0**2+220*S0*X+143*X**2)/3)
same(degree_j(Gs[17],2).subs({q:0,V:vr0}),3*W*(K+2*Pp-3*X))
same(degree_j(Gs[18],2).subs({q:0,V:vr0}),3*W*(L+2*Pp+S0+X/3))
same(degree_j(Gs[15],2).subs({q:0,V:vr0}).subs(kl),-20*W*(6*Pp+S0-5*X))
same(degree_j(Gs[19],2).subs({q:0,V:vr0}).subs(kl).subs(Pp,(5*X-S0)/6),
    -2*(5*S0**2+220*S0*X+143*X**2)/3)
assert factorint(220**2-4*5*143)=={2:2,3:2,5:1,11:1,23:1}
print('MF25_BOTHZERO_W_NO_FEEDBACK_548_OK',flush=True)
