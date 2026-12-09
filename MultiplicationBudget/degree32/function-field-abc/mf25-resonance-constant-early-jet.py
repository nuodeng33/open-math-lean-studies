"""First jet of the early class-three pivot at the constant-support center."""
from pickle import load
import sympy as S
from math import prod
ns,L,H,_=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
V=S.symbols(' '.join(ns)); s=dict(zip(ns,V))
p,r,q,t,b,u,v=(s[z] for z in ('p','r','q','t','b','u','v'))
def poly(P):
 return S.expand(sum(S.Rational(int(a.numerator),int(a.denominator))*prod(w**e for w,e in zip(V,E)) for E,a in P.items()))
origin={p:0,r:0,q:0,t:0}
jet=lambda f: S.expand(f.subs(origin)+sum(w*f.diff(w).subs(origin) for w in origin))
P={f'L{n}':poly(L[n]) for n in (11,7,3)}
P.update(H23=poly(H[23]),H19=poly(H[19]),H15=poly(H[15]))
for name,w in P.items():
 print(name,'u:',jet(w.diff(u)),'v:',jet(w.diff(v)),flush=True)
unit=P['L11'].diff(v)
assert unit.subs(origin)==2*b
for name,w in P.items():
 f=w.diff(u)*unit-w.diff(v)*P['L11'].diff(u)
 print('eliminated',name,jet(f),flush=True)
for name,w in P.items():
 f= S.factor(w.diff(u)*unit-w.diff(v)*P['L11'].diff(u))
 print('exact',name,f,flush=True)
 print('fixed',name,S.factor(w.subs({u:0,v:0}).subs(origin)),flush=True)
for n in (17,18):
 w=poly(H[n])
 print('exact H'+str(n),S.collect(w,[s[z] for z in ('A','U','a','h','k','l','i','J0')]),flush=True)
 print('jet H'+str(n),jet(w),flush=True)
pivots={name:S.factor(w.diff(u)*unit-w.diff(v)*P['L11'].diff(u)) for name,w in P.items()}
center_path={r:-p*p,q:0,t:5*p*p}
def modp4(w): return S.series(w,p,0,4).removeO().expand()
for name in ('L7','H23','H19'):
 assert modp4(pivots[name].subs(center_path))==0
assert modp4(pivots['H15'].subs(center_path))==80*b*p**3
assert modp4(pivots['L3'].subs(center_path))==80*b**2*p**3
for name in ('H15','L3'):
 assert jet(pivots[name])==0
assert S.expand((P['H23'].subs({u:0,v:0})*unit-P['L11'].subs({u:0,v:0})*P['H23'].diff(v)).subs(origin))==-4*s['J0']*s['i']
for n,d in ((17,s['k']),(18,s['l'])):
 e=poly(H[n]).subs({t:5*p*p+t})
 assert jet(e)==(-2*s['J0']*q if n==17 else -2*s['i']*q)+3*d*t
 assert S.expand(modp4(poly(H[n]).subs(center_path))-((40*s['h' if n==17 else 'a']-15*s['U' if n==17 else 'A'])*p**3))==0
print('Verified projected pivot cubic and exact centered forcing; H17/H18 corrected jets verified.',flush=True)
