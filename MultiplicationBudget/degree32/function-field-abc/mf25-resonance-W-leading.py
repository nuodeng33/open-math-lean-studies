"""Exact rank-one W locus and cross-row compatibility at beta=3alpha."""
from pathlib import Path
s=Path(__file__).with_name('mf25-resonance-first-odd-forcing.py').read_text()
exec(s[:s.index('ff=')])
M2=J[:,0:2]
W=S.factor(M2.det())
print('W (weighted)',W,flush=True)
print('W(p=0)',S.factor(W.subs(p,0)),flush=True)
W1=S.factor(W.subs(p,1))
print('W p1 factors',S.factor_list(W1),flush=True)
jj,UU,GG=S.symbols('J0 U G')
Y=jj*J[:,2]+UU*forcing.extract([1,3],[0])-GG*S.Matrix([1,0])
D=[S.factor(M2[:,i].row_join(Y).det().subs(p,1)) for i in range(2)]
for i,z in enumerate(D):print('compatibility row',i,S.collect(z,[jj,UU,GG]),flush=True)
print('fifth row coefficients',S.factor(M2[1,0].subs(p,1)),S.factor(M2[1,1].subs(p,1)),flush=True)
for g,m in S.factor_list(W1)[1]:
 print('component',g,'deg_b',S.degree(g,b),flush=True)
 for i,x in enumerate(D):print('comp',i,S.rem(S.expand(x),g,b).factor(),flush=True)
dr=S.Matrix([S.Rational(3,8),p/4,r/8])
H=J*dr+forcing.extract([1,3],[0])
print('full first odd cubic drift residuals',list(H.applyfunc(S.expand)),flush=True)
assert H.applyfunc(S.expand)==S.zeros(2,1)
from pickle import load
from functools import reduce
from operator import mul
src,low,high=load(open('/tmp/mf25-resonance-first-rank-degenerate-high.pkl','rb'))
ss=S.symbols(' '.join(src));u=dict(zip(src,ss))
HH=sum((S.Rational(int(a.numerator),int(a.denominator))*reduce(mul,[w**j for w,j in zip(ss,I)],S.Integer(1)) for I,a in high[2].items()),S.Integer(0))
HHres=S.expand(HH.subs({u['h']:3*u['U']/8,u['k']:u['p']*u['U']/4,u['J0']:u['r']*u['U']/8}))
print('high17 first odd cubic drift residual',HHres,flush=True)
assert HHres==0
