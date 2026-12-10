#!/usr/bin/env python3
"""Exact symbolic bidegree test for the pure kappa/L transverse quartic."""
from pathlib import Path
from sympy import Poly, Rational, expand, symbols, prod, factor

s=(Path(__file__).resolve().parent/'outer-beta3-exact-high-weights.py').read_text()
exec(s[:s.index('for n,expr in H.items():')])
A,Yh,L,K,I,J,V,W,Pp,Rr,Bb,X,S,F2,F3,F5=symbols('aa hh LL KK II JJ VV WW PP RR BB XX SS F2 F3 F5')
Vs=(L,S,Pp,K,V,X,I,J,q,Rr,W)
bas=(3-F3)*L+(3*F3-4)*S/2
frozen={Y[i]:{2:A*F2,3:Yh*F3,5:A*Yh*F5}.get(i,0) for i in range(2,13)}
Ds={d[2]:A,d[3]:Yh,d[4]:Pp,d[6]:A*L,d[7]:Yh*K,d[8]:Rr,
    d[9]:A*Yh*(V+bas),d[10]:A*(I+(3-F2)*Rr),d[11]:Yh*(J+(3-F3)*Rr),d[12]:Bb}
raw={}
for n,(u,v) in [(17,(0,1)),(18,(1,0)),(15,(1,1)),(23,(1,1)),(19,(1,1))]:
    f=H[n].subs(d[5],D7exact).subs(Ds).subs(frozen).subs(t,W)
    P=Poly(f,A,Yh); r=0
    for (i,j),c in P.terms():
        assert j>=v and (j-v)%2==0
        iy=(j-v)//2;i0=i-u+iy
        assert i0>=0 and i0%2==0
        r+=c*X**(i0//2)*S**iy
    raw[n]=expand(r)
    print('row',n,'normalized',flush=True)

res0={F2:0,F3:0,F5:0}
base=[(1,0),(1,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2)]
def init(f,target,after=False,strip=False):
    m=0;fails=[]
    for ex,c in Poly(f,*Vs).terms():
        if strip and not ex[5]:continue
        if not strip and target==(2,1) and not after and ex[5]:continue
        ls=list(ex)
        if strip:ls[5]-=1
        weights=list(base)
        weights[9]=(1,0)
        if after:weights[5]=(-1,2)
        r=sum(e*w[0] for e,w in zip(ls,weights))
        s=sum(e*w[1] for e,w in zip(ls,weights))
        rr,ss=r-target[0],s-target[1]
        if ss>=0 and rr+ss>=0:
            if rr==ss==0 and not (after and ex[5]) and not ex[9]:
                m+=c.subs(res0)*prod(x**a for x,a in zip(Vs,ls)) if hasattr(c,'subs') else c*prod(x**a for x,a in zip(Vs,ls))
        else:
            fails.append((r,s,tuple(ls),c))
    return expand(m),fails

expected={
 17:-15*L**2+10*L*S+3*S**2,
 23:2*V-6*K+36*Pp,
 19:-2*(3*K*L+3*K*S+6*Pp*L-14*Pp*S),
 18:-3*(K**2*S+4*K*Pp*S+5*L*Pp**2-L*W-11*Pp**2*S-S*W),
 15:-4*(3*K**2*S+6*K*L*Pp-12*K*Pp*S-3*L*Pp**2-3*L*W+4*Pp**2*S+2*S*W),
}
for n,target,hyp in [(17,(2,0),'strip'),(17,(2,1),'without'),(23,(0,1),'after'),(19,(1,1),'after'),(18,(1,2),'after'),(15,(1,2),'after')]:
    f,fail=init(raw[n],target,after=hyp=='after',strip=hyp=='strip')
    assert not fail,(n,hyp,fail[:3])
    assert expand(f-(0 if hyp=='without' else expected[n]))==0
    print(n,hyp,'verified bidegree',target,flush=True)
C=symbols('C')
B,G,T=[expected[n].subs({S:1,L:C}) for n in (19,18,15)]
D=expand(G.coeff(W)*T-T.coeff(W)*G)
Q=27*C**4-54*C**3-54*C**2+162*C-65
kr=-Rational(2,3)*(3*C-7)*Pp/(C+1)
assert expand((D.subs(K,kr)*3*(C+1)**2).cancel()-40*Pp**2*Q)==0
assert B.subs(C,-1)==40*Pp
assert expand(G.subs(C,-1).subs(Pp,0))==-3*K**2
assert 10**2+4*15*3==4*70
p=11
f=Poly(Q,C,modulus=p).monic(); x=Poly(C,C,modulus=p); y=x
def pw(u,k):
    a=Poly(1,C,modulus=p)
    while k:
        if k%2:a=(a*u).rem(f)
        u=(u*u).rem(f);k//=2
    return a
for j in range(1,5):
    y=pw(y,p)
    if j==2:assert (y-x).gcd(f).degree()==0
assert y==x and f.degree()==4

for n,expect_w,wt in [(17,3*(K+2*Pp-3*X),(0,1)),(18,3*(L+S),(1,0)),(15,4*(3*L-2*S),(1,0))]:
    f=raw[n]
    assert Poly(f,W).degree()<=1
    coeff=expand(f.coeff(W))
    g,fail=init(coeff,wt)
    assert not fail and expand(g-expect_w)==0
    no=f.subs(W,0)
    g,fail=init(no,(2,0),strip=True)
    assert not fail
    g,fail=init(no.subs(X,0),(1,2))
    assert not fail and (n!=17 or g==0)
assert not raw[23].has(W)
assert raw[23].subs({X:0,Pp:0,K:0,V:0,I:0,J:0,q:0})==0
assert expand(raw[23].coeff(V,1).subs({v:0 for v in Vs if v!=V}).subs(res0)-2)==0
print('MF25_KAPPA_L_PURE_TRANSVERSE_R_WIDENED_592_OK',flush=True)
