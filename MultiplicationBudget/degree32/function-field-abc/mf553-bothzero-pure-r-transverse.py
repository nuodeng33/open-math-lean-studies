#!/usr/bin/env python3
"""Exact transverse jets and anisotropic conic in the pure-R direction."""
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
        if ix+iy+sum(v for w,v in zip(basis,idx[2:]) if w not in (Rr,W))>stage:continue
        co*=X**ix*S0**iy
        for w,j in zip(basis,idx[2:]):co*=w**j
        out+=co
    return expand(out)
U,Z,T=symbols('F2 F3 F5')
Fs={Y[j]:{2:A*U,3:Hh*Z,5:A*Hh*T}.get(j,0) for j in range(2,13)}
Ds={k:v.subs({I:I+(3-U)*Rr,J:J+(3-Z)*Rr}) for k,v in Dsub.items() if k!=d[5]}
Gs={}
vars0=(Pp,L,K,I,J,V,q,X,S0)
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
  if n==19: assert ds==0
  if n in (17,18,15): assert expand(ds.subs(W,0))==0
  print('H',n,'exact frozen baseline and linear certified',flush=True)
R,*Zz=ring('aa,hh,LL,KK,II,JJ,VV,PP,RR,BB,F2,F3,F5',QQ)
ar,hr,lr,kr,ir,jr,vr,pr,rr,br,f2,f3,f5=Zz
Pc,Xr=ring('x',R)
y2,y3,y5=ar*f2,hr*f3,ar*hr*f5
d5=(y5-6*ar*hr+3*hr*y2+3*ar*y3-2*y2*y3)/3
c5=6*ar*hr-2*ar*y3-2*hr*y2-2*d5+y5
DR=Xr**12+ar*Xr**10+hr*Xr**9+pr*Xr**8+d5*Xr**7+ar*lr*Xr**6+hr*kr*Xr**5+rr*Xr**4+ar*hr*vr*Xr**3+ar*(ir+(3-f2)*rr)*Xr**2+hr*(jr+(3-f3)*rr)*Xr+br
Yrem=(Xr**32+y2*Xr**30+y3*Xr**29+y5*Xr**27).rem(DR)
for n,deg,co in [(5,(0,1),2*hr-y3),(6,(1,0),2*ar-y2),(3,(1,1),-c5),(11,(1,1),0),(7,(1,1),0),(9,(0,1),0),(10,(1,0),0)]:
    out=0
    z=Yrem.get((n,),R.zero)+co*Yrem.get((8,),R.zero)
    for (i,j,*dr,bb,uf,zf,tf),val in z.items():
        assert j>=deg[1] and (j-deg[1])%2==0
        iy=(j-deg[1])//2
        ix=i-deg[0]+iy
        assert ix>=0 and ix%2==0
        ix//=2
        if ix+iy+sum(dr[:-1])>2:continue
        coef=Rational(str(val))*X**ix*S0**iy*Bb**bb*U**uf*Z**zf*T**tf
        out+=coef*prod(w**k for w,k in zip((L,K,I,J,V,Pp,Rr),dr))
    z=expand(out.subs(V,V+v0))
    d0=z.subs(dict.fromkeys(vars0,0))
    ds=expand(sum(v*z.diff(v).subs(dict.fromkeys(vars0,0)) for v in vars0))
    Ls[n]=z
    if n not in (5,6,3): assert d0==0
    print('R translated',n,flush=True)

basis=(Pp,Rr,L,K,I,J,V,q,W)
F={j:symbols('F'+str(j)) for j in range(2,13)}
lb={4:4,6:4,7:4,8:8,9:4,10:8,11:8,12:12}
fs={Y[j]:(A if j%4==2 else Hh if j%4==3 else A*Hh if j%4==1 else 1)*F[j] for j in F}
for n,deg in [(17,(0,1)),(18,(1,0)),(15,(1,1)),(23,(1,1)),(19,(1,1))]:
    G=Poly(H[n].subs(d[5],D7exact).subs(Ds).subs(fs).subs(t,W),A,Hh,*basis,*F.values())
    arr=0
    for (i,j,*ixs),co in G.terms():
        assert j>=deg[1] and (j-deg[1])%2==0
        iy=(j-deg[1])//2
        ix=i-deg[0]+iy
        assert ix>=0 and ix%2==0
        dr,fr=ixs[:len(basis)],ixs[len(basis):]
        wt=sum(lb[j]*v for j,v in zip(F,fr) if j in lb)
        if 0<wt<8 and ix+iy+sum(v for w,v in zip(basis,dr) if w not in (Rr,W))==0:
            arr+=co*prod(z**p for z,p in zip(F.values(),fr))*prod(w**p for w,p in zip(basis,dr))
    if n==19: assert expand(arr)==0
    if n in (17,18,15): assert expand(arr.subs(W,0))==0
    print('pure translated late bound',n,flush=True)

def same(x,y): assert expand(x-y)==0,(x,y)
def degree_j(f,n):
    f=f.subs({U:0,Z:0,T:0})
    return expand(sum(co*prod(w**i for w,i in zip(vars0,idx)) for idx,co in Poly(f,*vars0).terms() if sum(idx)==n))
def first(f): return degree_j(f,1).subs(Rr,0)
same(first(Ls[9]),2*Bb*J)
same(first(Ls[10]),2*Bb*I)
same(first(Ls[7]),-4*Bb*(I+J))
same(first(Ls[11]-Bb*Gs[23]),80*Bb*q)
v0=3*K+3*L-18*Pp-2*S0+22*X
same(first(Gs[23]).subs({q:0,V:v0}),0)
same(first(Gs[17]),3*W*(K+2*Pp-3*X))
same(first(Gs[18]),W*(3*L+6*Pp+3*S0+X))
same(first(Gs[15]).subs(V,v0).subs({K:3*X-2*Pp,L:-2*Pp-S0-X/3}),-20*W*(6*Pp+S0-5*X))
same(degree_j(Gs[19],2).subs({q:0,V:v0,Rr:0,W:0}).subs({K:3*X-2*Pp,L:-2*Pp-S0-X/3}).subs(Pp,(5*X-S0)/6),
    -2*(5*S0**2+220*S0*X+143*X**2)/3)

pure={5:Rr**3*(3*Z-8),6:Rr**3*(3*U-8),3:-Rr**3*(2*U*Z-6*U-6*Z-T+24)/3}
for n in pure:
    z=Ls[n]
    same(z.subs(dict.fromkeys(vars0,0)),pure[n])
    exact1=expand(sum(v*z.diff(v).subs(dict.fromkeys(vars0,0)) for v in vars0))
    same(exact1.subs(Rr,0),0)
print('pure R cubes and exact transverse linear R multiples',flush=True)
for j in lb:
    sc={0:R.one,1:ar*hr,2:ar,3:hr}[j%4]
    ym=(sc*Xr**(32-j)).rem(DR)
    for n,deg,co in [(5,(0,1),2*hr-y3),(6,(1,0),2*ar-y2),(3,(1,1),-c5)]:
        out=ym.get((n,),R.zero)+co*ym.get((8,),R.zero)
        for (i,k,*dr,bb,uf,zf,tf),val in out.items():
            assert k>=deg[1] and (k-deg[1])%2==0
            iy=(k-deg[1])//2
            ix=i-deg[0]+iy
            assert ix>=0 and ix%2==0
            if ix+iy+sum(dr)==0: assert lb[j]>=8,(n,j)
    print('low late bound after R translation',j,flush=True)
def rco(f): return degree_j(f,1).coeff(Rr,1)
same(rco(Ls[5]),6*Bb*(3*X-2*Pp-K))
same(rco(Ls[6]),-6*Bb*(2*Pp+X/3+S0+L))
same(rco(Ls[3]),Bb*(-6*K-6*L+96*Pp+14*S0-64*X-4*V))
ZZ=symbols('Z_R')
kf=3*X-2*Pp-4*ZZ/3
lf=-2*Pp-S0-X/3-4*ZZ/3
res3=rco(Ls[3]).subs(V,v0).subs({K:kf,L:lf})-8*Bb*ZZ
same(res3,40*Bb*(6*Pp+S0-5*X+ZZ))
c=5*S0**2+220*S0*X+143*X**2+11*ZZ**2
same(degree_j(Gs[19],2).subs({q:0,V:v0,Rr:0,W:0}).subs({K:kf,L:lf}).subs(Pp,(5*X-S0-ZZ)/6),-2*c/3)
Y0=symbols('Y0')
same(5*c,(5*(S0+22*X))**2+55*ZZ**2-5*2277*X**2)
assert 2277==9*11*23 and (-55)%23 not in {i*i%23 for i in range(23)}
print('MF25_PURE_R_TRANSVERSE_553_OK',flush=True)
