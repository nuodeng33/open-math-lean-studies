from pathlib import Path
import json,sys
from sympy import Poly,QQ,Rational,symbols,binomial,expand
from sympy.polys.galoistools import gf_pow_mod,gf_gcd,gf_sub
from sympy.polys.domains import ZZ
d=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_suffix('.json')).read_text())
r,l,z,s=symbols('r l z s');p=10111
P=lambda a: Poly.from_list([Rational(x) for x in a],r,domain=QQ)
Z,W,H,G=[[P(a).shift(-1) for a in F] for F in d['equations']]
assert min(map(len,(Z,W,H,G)))>=9
def jet(F,depth):
 return expand(sum(co.nth(j)*s**i*z**j for i,co in enumerate(F[:depth+1]) for j in range(depth+1-i)))
def reg(f):return int(f.p)*pow(int(f.q),-1,p)%p
J=jet(Z,2)
assert expand(J-339738624000000*(3*z-4*s)**2)==0
# Substitute r+1=(4/3+z)s into the first normal chart and compare all terms of total degree <=2 after removing s².
v=expand(jet(Z,4).subs(z,(Rational(4,3)+z)*s))
PZ=Poly(v,s,z,domain=QQ)
U=expand(sum(c*s**(i-2)*z**j for (i,j),c in PZ.terms() if i+j<=4))
A=Rational(3057647616000000);B=Rational(38900072448000000);C=Rational(123638906880000000)
assert expand(U-(A*z*z+B*s*z+C*s*s))==0
assert all(reg(x)!=0 for x in (A,C,Rational(339738624000000)))
Q=Poly(A*l*l+B*l+C,l,domain=QQ)
roots=[Rational(-223,36),Rational(-235,36)]
assert Q==A*Poly(l-roots[0],l,domain=QQ)*Poly(l-roots[1],l,domain=QQ)
assert reg(roots[0]-roots[1])!=0
# Substitute r+1=4s/3+l*s² under the second blowup. Higher unseen coefficients cannot affect order six.
V=Poly(expand(jet(H,6).subs(z,Rational(4,3)*s+l*s*s)),s)
assert all(V.nth(i)==0 for i in range(6))
test=[reg(V.nth(6).subs(l,x)) for x in roots]
assert test==[3715,3681]
# Independent proof that the other b-infinity residue, the quartic, has degree four mod 10111.
q=P(d['q'])
f=[int(c)%p for c in q.all_coeffs()]
x=[1,0]
assert f[0]!=0
assert not gf_sub(gf_pow_mod(x,p**4,f,p,ZZ),x,p,ZZ)
assert gf_gcd(f,gf_sub(gf_pow_mod(x,p**2,f,p,ZZ),x,p,ZZ),p,ZZ)==[1]
print('294 certified two p-adic normal blowups above r=-1; both remaining tangent residues violate H17, mod 10111')
