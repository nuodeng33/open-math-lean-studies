"""Pure constant quartic support, when class-three inputs have order eta^5."""
from pickle import load,dump
import sympy as S
from math import prod
ns,L,H,E=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
vars=S.symbols(' '.join(ns));v=dict(zip(ns,vars))
g,h,k,a,l,u,w,F,s,tau=S.symbols('g h k a l u v F s tau')
r={v['p']:0,v['r']:0,v['b']:1,v['A']:0,v['U']:0,v['J0']:S.Rational(1,2),v['i']:S.Rational(1,2),v['nu']:1}
def ev(x):
 p=S.expand(sum((S.Rational(int(a.numerator),int(a.denominator))*prod(v0**i for v0,i in zip(vars,K)) for K,a in x.items()),S.Integer(0)).subs(r,simultaneous=True))
 return p
Z={n:ev(D) for n,D in L.items()}
Z[7]+=s
Z['freeze']=F-tau*s*s
H={n:ev(x) for n,x in H.items()}
for n,x in Z.items():print('low',n,x,flush=True)
for n,x in H.items():print('high',n,x,flush=True)
dump((Z,H),open('/tmp/mf25-resonance-constant-support-regular.pkl','wb'))
