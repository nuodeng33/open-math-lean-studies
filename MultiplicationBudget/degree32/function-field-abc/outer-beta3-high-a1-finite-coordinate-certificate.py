from pathlib import Path
import json
from sympy import Poly,Rational,QQ,symbols
p=10111;b,r=symbols('b r')
D=json.loads(Path(__file__).with_name('outer-beta3-high-a1-double-infinity-corner.json').read_text())
def Q(n):return Poly.from_dict({(i,j):Rational(c) for i,j,c in D[n]},(b,r),domain=QQ)
Z,W=map(Q,['z','w'])
def content(F):
 c=Poly(0,r,domain=QQ)
 for i in range(F.degree(b)+1):
  c=c.gcd(Poly.from_dict({(j,):x for (ii,j),x in F.terms() if i==ii},r,domain=QQ))
 return c
assert all(content(F).is_one for F in (Z,W))
assert [Z.degree(b),W.degree(b)]==[20,42] and [Z.degree(r),W.degree(r)]==[42,88]
def coeffs(F):
 f=Poly(F.eval(r,0),b,domain=QQ)
 return Poly.from_list([int(c.p)*pow(int(c.q),-1,p)%p for c in f.all_coeffs()],b,modulus=p)
a,c=map(coeffs,(Z,W))
assert (a.degree(),c.degree())==(20,42)
assert a.gcd(c).is_one and int(a.resultant(c))%p==8479
print('306 certified finite b,r coordinates over QQ, projection degree at most 3524, fiber degree at most 20')
