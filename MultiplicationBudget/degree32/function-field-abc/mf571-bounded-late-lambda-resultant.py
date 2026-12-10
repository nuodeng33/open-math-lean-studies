#!/usr/bin/env python3
"""Exact frozen jets and resultant certificate in the late lambda-leading sector."""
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
  Gs[n]=jet(H[n].subs(d[5],D7exact).subs(Ds).subs(Fs).subs(t,W),deg,3)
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
def homogeneous(f,n,vs=vars0):
    return expand(sum(c*prod(w**i for w,i in zip(vs,ex)) for ex,c in Poly(f,*vs).terms() if sum(ex)==n))
# t-linear degree2 carries a genuine leading angular variable; all other exact
# quadratic terms in high17 and high18 have q paired with I, J, or R.
for n in (17,18):
    deg2=homogeneous(Gs[n],2)
    tjet=deg2.coeff(W,1)
    clean=expand(deg2-W*tjet)
    print(n,'exact non-t quadratic',factor(clean),flush=True)
    # all factors outside q are variables that vanish beyond initial z.
    assert expand(clean.subs(q,0))==0
    assert expand(clean.subs({I:0,J:0,Rr:0}))==0
    assert expand(tjet.subs({K:0,L:0,Pp:0,X:0,S0:0,V:0}))==0
    jd=homogeneous(Gs[n],3).subs({q:0,W:0,Rr:0,I:0,J:0,X:0,S0:0,U:0,Z:0,T:0})
    expect=10*Pp**3-15*(K if n==17 else L)*Pp**2
    assert expand(jd-expect)==0
res0=dict.fromkeys((U,Z,T),0)
assert expand(homogeneous(Gs[17],2).coeff(W,1).subs(res0).subs({X:0,S0:0})-3*(K+2*Pp))==0
assert expand(homogeneous(Gs[18],2).coeff(W,1).subs(res0).subs({X:0,S0:0})-3*(L+2*Pp))==0
diff=homogeneous(Ls[11]-Bb*Gs[23],1)
assert expand(diff-q*diff.coeff(q))==0
assert expand(diff.coeff(q).subs(res0)-80*Bb)==0
g19=homogeneous(Gs[19],2).subs(res0).subs({q:0,W:0,Rr:0,I:0,J:0,X:0,S0:0,V:3*K+3*L-18*Pp})
assert expand(g19+6*((K+2*Pp)*(L+2*Pp)-20*Pp**2))==0
print('MF25_LATE_R_W_P_NONZERO_559_OK',flush=True)

# Tilt offsets have exact first jets after keeping early freezing.
for n,expected in [(7,2*Bb*((Z-2)*(I+(U-3)*Rr)+(U-2)*(J+(Z-3)*Rr))),
                   (9,2*Bb*(J+(Z-3)*Rr)),(10,2*Bb*(I+(U-3)*Rr))]:
    assert expand(homogeneous(Ls[n],1)-expected)==0
# In the shifted inner coordinates K+2P,L+2P, same cubic coefficient.
ka,la,om=symbols("ka la om")
f=10*Pp**3-15*K*Pp**2+3*om*(K+2*Pp)
g=10*Pp**3-15*L*Pp**2+3*om*(L+2*Pp)
assert expand((f-g).subs({K:ka-2*Pp,L:la-2*Pp})-(3*om-15*Pp**2)*(ka-la))==0
assert expand(f.subs(K,ka-2*Pp).subs(om,5*Pp**2)-40*Pp**3)==0
print("MF25_LATE_P_SQRT5_CERTIFIED_559_OK",flush=True)

degree2=homogeneous(Gs[15],2)
wco=degree2.coeff(W,1)
part=expand(degree2-W*wco)
assert expand(part.subs(q,0))==0
assert expand(part.subs({I:0,J:0,Rr:0}))==0
assert expand(wco.subs({K:0,L:0,Pp:0,X:0,S0:0,V:0}))==0
v0=3*K+3*L-18*Pp-2*S0+22*X
kl={K:3*X-2*Pp,L:-2*Pp-S0-X/3}
assert expand(wco.subs(res0).subs(V,v0).subs(kl)+20*(6*Pp+S0-5*X))==0


from itertools import combinations
from sympy import resultant, gcd, together
def same(a,b): assert expand(a-b)==0,(a,b)
v0=3*K+3*L-18*Pp-2*S0+22*X
def angular(f,k):
    return homogeneous(f,k).subs(res0).subs({q:0,I:0,J:0,Rr:0,W:0,V:v0}).subs({X:1,S0:0})
q0=expand(angular(Gs[19],2))
ds,hs=[],[]
for n in (17,18,15):
    wco=homogeneous(Gs[n],2).coeff(W,1)
    ds.append(expand(wco.subs(res0).subs({q:0,I:0,J:0,Rr:0,V:v0}).subs({X:1,S0:0})))
    hs.append(expand(angular(Gs[n],3)))
print("t coefficient",ds,flush=True)
for v,w in zip(ds,[3*K+6*Pp-9,3*L+6*Pp+1,12*K+12*L-72*Pp+68]): same(v,w)
quad=30*Pp**2-50*Pp-3
same(q0.subs(L,-2*Pp-Rational(1,3)),4*quad)
assert 50**2+4*30*3==4*715
den=q0.coeff(K)
num=-q0.subs(K,0)
ns=[]
for i,j in combinations(range(3),2):
    angular_minor=ds[i]*hs[j]-ds[j]*hs[i]
    q=together(angular_minor.subs(K,num/den)).as_numer_denom()[0]
    ns.append(expand(q))
rs=[Poly(resultant(a,b,L),Pp,domain=QQ) for a,b in combinations(ns,2)]
assert all(not r.is_zero for r in rs)
g=rs[0].gcd(rs[1]).gcd(rs[2]).monic()
co=[11664000000,-38880000000,-978350400000,9008215200000,-8231602320000,
    -232796954880000,1467523825560000,-4517444552400000,8577010601359200,
    -10709266435639200,8844143181073200,-4596351140447040,1237544957150320,
    13068520403592,-99335891356620,11864726579196,5160357235908,-778619352204,-147654921987]
Q=Poly.from_list(co,Pp,domain=QQ)
assert g==(Poly(quad,Pp,domain=QQ)*Q).monic()
mod=37
m=Poly.from_list(co,Pp,modulus=mod).monic()
assert m.degree()==18
x=Poly(Pp,Pp,modulus=mod)
def pmod(z,n):
    acc=Poly(1,Pp,modulus=mod)
    while n:
        if n%2:acc=(acc*z).rem(m)
        z=(z*z).rem(m);n//=2
    return acc
p=x
for i in range(1,19):
    p=pmod(p,mod)
    if i in (6,9):assert (p-x).gcd(m).degree()==0
assert p==x
print("MF25_LATE_LAMBDA_RESULTANT_18_571_OK",flush=True)
