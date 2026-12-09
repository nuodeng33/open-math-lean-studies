from pickle import load
from sympy import symbols,expand,Rational,resultant,factor,gcd
from functools import reduce
ns,lo,hi,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
V={n:symbols(n) for n in ns};b,r,p,h,k,q,t=(V[n] for n in ('b','r','p','h','k','q','t'))
def ev(D):
 return expand(sum(Rational(str(v))*reduce(lambda x,y:x*y,(V[n]**int(j) for n,j in zip(ns,e) if j),1) for e,v in D.items()).subs({V['A']:0,V['U']:0,V['nu']:0,V['J0']:0,V['a']:0,V['l']:0,V['i']:0,V['u']:0,V['v']:0,V['F']:0}))
L={n:ev(lo[n]) for n in (9,5)}
H=ev(hi[17])
print('L',L,'H17cubic',H.coeff(q,3),'H17slope',H.coeff(t),flush=True)
for g in (0,1):
 P=[z.subs(p,g) for z in L.values()]
 if g==0:P=[z.subs(r,1) for z in P]
 T=[z.coeff(k) for z in P]; S=[expand(z.subs(k,-2*g*h)).coeff(h) for z in P]
 print('p',g,'Qdom coeffs',T,'Tdom coeffs',S,flush=True)
 for z in (T,S):
  print('elim',factor(resultant(*z,b)) if g else factor(gcd(*z)),flush=True)

assert H.coeff(q,3)==-64*h and H.coeff(t)==6*h*p+3*k
T=[L[n].subs(p,1).coeff(k) for n in (9,5)]
C=[expand(L[n].subs({p:1,k:-2*h})).coeff(h) for n in (9,5)]
f=3*r**3-6*r*r+9*r-4
assert expand(resultant(*T,b)+6*f)==0 and expand(resultant(*C,b)+2*(r+16)*f)==0
assert L[9].subs({p:0,r:1}).coeff(k)==-3 and L[5].subs({p:0,r:1}).coeff(h)==1
from pathlib import Path
src=Path(__file__).with_name('outer-beta3-exact-high-weights.py').read_text()
exec(src[:src.index('for n,expr in H.items():')])
P=Poly(H[17].subs(d[5],D7exact),q,t)
assert P.coeff_monomial(q**3)==-64*d[3]+24*Y[3]
assert {m for m,c in P.terms() if c}=={(3,0),(2,0),(1,0),(0,1),(0,0)}
print('Exact untruncated high17 q and t support verified.',flush=True)
