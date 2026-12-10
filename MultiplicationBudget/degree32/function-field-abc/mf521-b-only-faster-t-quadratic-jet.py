from pathlib import Path
from sympy import *
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
s=Path(__file__).with_name('outer-beta3-exact-high-weights.py').read_text()
exec(s[:s.index('for n,expr in H.items():')])
A,Hh,L,K,I,J,V,W,Pp,Rr,Bb,X,S0,Ft,Uu=symbols('aa hh LL KK II JJ VV WW PP RR BB XX SS TT UU')
Dsub={d[2]:A,d[3]:Hh,d[4]:Pp,d[5]:-2*A*Hh,d[6]:A*L,d[7]:Hh*K,d[8]:Rr,d[9]:A*Hh*V,d[10]:A*I,d[11]:Hh*J,d[12]:Bb}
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
high={}
for n,deg in [(17,(0,1)),(18,(1,0)),(15,(1,1)),(23,(1,1)),(19,(1,1))]:
    G=Poly(H[n].subs(d[5],D7exact).subs(Fy).subs(Dsub),t)
    F=G.nth(0) if n in (23,19) else G.nth(1)+W*G.nth(0)
    high[n]=jet(expand(F),deg,2)
    print('H',n,high[n],flush=True)

R,*Z=ring('aa,hh,LL,KK,II,JJ,VV,PP,RR,BB',QQ)
ar,hr,lr,kr,ir,jr,vr,pr,rr,br=Z
Pc,Xr=ring('x',R)
DR=Xr**12+ar*Xr**10+hr*Xr**9+pr*Xr**8-2*ar*hr*Xr**7+ar*lr*Xr**6+hr*kr*Xr**5+rr*Xr**4+ar*hr*vr*Xr**3+ar*ir*Xr**2+hr*jr*Xr+br
Yrem=(Xr**32).rem(DR)
def lowjet(P,deg,N):
    out=0
    for idx,co in P.items():
        ix,iy=idx[:2]
        if iy<deg[1] or (iy-deg[1])%2:raise Exception((idx,deg))
        iy=(iy-deg[1])//2
        ix=ix-deg[0]+iy
        if ix<0 or ix%2:raise Exception((idx,deg))
        ix//=2
        if ix+iy+sum(idx[2:-1])>N:continue
        co=Rational(str(co))*Bb**idx[-1]*X**ix*S0**iy
        for w,j in zip((L,K,I,J,V,Pp,Rr),idx[2:-1]):co*=w**j
        out+=co
    return expand(out)
def zz(i):return Yrem.get((i,),R.zero)
low={}
for n,deg,corr in [(5,(0,1),2*hr),(6,(1,0),2*ar),(11,(1,1),0),(7,(1,1),0),(3,(1,1),-10*ar*hr),(9,(0,1),0),(10,(1,0),0)]:
    low[n]=lowjet(zz(n)+corr*zz(8),deg,2)
    print('R',n,low[n],flush=True)

lin=lambda z: sum(c*m for m,c in zip((Pp,Rr,L,K,I,J,V,q,W,X,S0),
        [z.diff(u).subs({v:0 for v in (Pp,Rr,L,K,I,J,V,q,W,X,S0)})
         for u in (Pp,Rr,L,K,I,J,V,q,W,X,S0)]))
target={K:-2*Pp+3*X,L:-2*Pp-S0-X/3,V:10*Pp+5*S0/3-10*X/3}
eqs=[lin(high[n]) for n in (17,18,15)]+[lin(low[11]),lin(high[23])]
assert expand(lin(low[11])-Bb*(lin(high[23])+80*q))==0
sol=solve(eqs,[K,L,V,Pp,q],dict=True)[0]
assert sol[Pp]==(5*X-S0)/6 and sol[q]==0
assert all(expand(sol[k0]-v0.subs(Pp,sol[Pp]))==0 for k0,v0 in target.items())
assert all(z.diff(W).subs({u:0 for u in (W,Pp,Rr,L,K,I,J,V,q,X,S0)})==0 for z in (high[17],high[18],high[15]))
assert expand(lin(high[19]))==0
rel=expand(high[19].subs(sol,simultaneous=True))
assert expand(rel+Rational(2,3)*(5*S0**2+220*S0*X+143*X**2))==0
D=220**2-4*5*143
assert D==36*1265 and factorint(1265)=={5:1,11:1,23:1}
print('MF25_B_ONLY_FAST_T_QUADRATIC_ANGULAR_JET_OK',flush=True)
