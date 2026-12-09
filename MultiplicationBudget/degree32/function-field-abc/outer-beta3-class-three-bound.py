from pickle import load
from sympy import symbols,expand,Rational,Poly
from functools import reduce
ns,lo,_,_=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
v={n:symbols(n) for n in ns}
b,p,r=(v[n] for n in ('b','p','r'))
def poly(D):
 return expand(sum(Rational(str(c))*reduce(lambda a,b:a*b,(v[k]**int(j) for k,j in zip(ns,e) if j),1) for e,c in D.items()))
A={n:poly(lo[n]).coeff(v['v']) for n in (11,7,3)}
assert A[11]==2*b+4*p**3-6*p*r
assert A[7]==-4*b*p-p**4+6*p*p*r-3*r*r
assert A[3]==6*b*p**2-4*b*r+p**5-4*p**3*r+3*p*r*r
assert expand(A[3].subs({p:1,b:3*r-2}))==-(9*r*r-22*r+11)
assert Poly(9*r*r-22*r+11,r).is_irreducible
assert A[7].subs(p,0)==-3*r*r and A[11].subs({p:0,r:0})==2*b
# The prefix comes from the exact high27 recurrence; validate the
# resulting first-layer coefficient against the original generator.
assert poly(lo['prefix'])==3*v['u']-v['F']+6*v['a']*v['h']-3*v['h']*v['A']-3*v['a']*v['U']+2*v['A']*v['U']
print('Class-three low slope identities, true prefix, and exceptional quadratic verified.',flush=True)
