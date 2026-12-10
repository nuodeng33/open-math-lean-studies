#!/usr/bin/env python3
"""Necessary high-/low-jet system on the next pure-kappa wall, not a lift."""
from pathlib import Path
src=Path(__file__).resolve().with_name("mf600-kappa-exact-R-high19-tilted-offset.py")
exec(compile(src.read_text(),str(src),"exec"))
pure={Pp:0,K:0,V:0,X:0,I:0,J:0,q:0,W:0}
assert expand(low[7].subs(pure).subs(res0)-Rr**2*(-18*L+2*S))==0
st=Rr**2*(-6*Pp-3*K)
u=0
for ex,c0 in Poly(low[9],*Vs).terms():
 l,s,p,k,v,x,i,j,qq,r,w=ex
 if r==2 and p+k==1 and sum(ex)==3:
    u+=c0*prod(a**e for a,e in zip(Vs,ex))
assert expand(u.subs(res0)-st)==0
assert [expand(raw[n].coeff(q,1).coeff(I,1).subs(res0)).subs(z0) for n in (17,18,15)]==[0,-2,8]
C,Zr=symbols("C Zr")
qI=-3*Zr*(1-9*C)**2*(K+2*Pp)/(320*Bb**4)
H18=expected[18].subs({S:1,L:C})-2*qI
H15=expected[15].subs({S:1,L:C})+8*qI
H19=expected[19].subs({S:1,L:C})
elim=expand(H18.coeff(W)*H15-H15.coeff(W)*H18)
kval=-Rational(2,3)*(3*C-7)*Pp/(C+1)
quad=27*C**4-54*C**3-54*C**2+162*C-65
term=1458*C**4+1377*C**3-117*C**2-33*C+3
want=Pp*(80*Bb**4*quad*Pp-Zr*term)
assert expand((elim.subs(K,kval)*6*Bb**4*(C+1)**2-want).cancel())==0
print("exact sixth-wall elimination has rational branch P=R^6*N/(80*b^4*quartic)")
# C=0,b=R=kappa=1, and P,K active. Solve W and check all three.
vals={C:0,Bb:1,Zr:1,Pp:-Rational(3,5200),K:-Rational(7,2600)}
assert H19.subs(vals)==0
wv=-(H18.subs(W,0)/H18.coeff(W)).subs(vals)
assert H18.subs(vals|{W:wv})==H15.subs(vals|{W:wv})==0
print("rational normalized jet witness:", {str(k):str(v) for k,v in (vals|{W:wv}).items()})
print("MF25_PURE_KAPPA_R_SIXTH_WALL_NECESSARY_SYSTEM_601_OK")
