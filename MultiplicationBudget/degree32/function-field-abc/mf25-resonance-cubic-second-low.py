"""Exact low compatibility at cubic resonance once eta^3 class-three rows clear."""
from pathlib import Path
p=Path(__file__).with_name('mf25-resonance-cubic-first-high.py').read_text()
exec(p[:p.index('l=list(map')])
from operator import mul
from functools import reduce
src,L0,H0,T0=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
X=S.symbols(' '.join(src))
aa,ll,ii,uu,vv,A,F,nu=S.symbols('a l i u v A F nu')
P=S.QQ.frac_field(h,k,U,A,F,aa,ll,ii,uu,vv,q,t,nu)
def R(g):
 return S.rem(S.expand(g),f,r,domain=P).expand()
def e(d):
 y=sum((S.Rational(int(a.numerator),int(a.denominator))*reduce(mul,[x**j for x,j in zip(X,I)],S.Integer(1)) for I,a in d.items()),S.Integer(0))
 return R(y.subs({p_sym:1,b:b3,J0:J*U}))
p_sym=S.Symbol('p')
L=[e(L0[i]) for i in (6,11,7,3,'prefix')]+[e(T0)]
for i,y in zip((6,11,7,3,'prefix',10),L):print(i,S.collect(y,[aa,ll,ii,uu,vv,F]),flush=True)
assert R(L[0]-L[-1])==0
ic=R(-L[-1].subs(ii,0)*S.invert(L[-1].coeff(ii),f,r))
B11=R(L[1].subs(ii,ic))
vc=R(-B11.subs(vv,0)*S.invert(B11.coeff(vv),f,r))
uc=R(-L[4].subs(uu,0)/3)
m,n=[R(y.subs({ii:ic,vv:vc,uu:uc},simultaneous=True)) for y in L[2:4]]
det=R(m.coeff(aa)*n.coeff(ll)-m.coeff(ll)*n.coeff(aa))
print('i, u, v',ic,uc,vc,flush=True)
print('reduced low2x2 determinant',S.factor(det),flush=True)
print('reduced inhomogeneous',m.subs({aa:0,ll:0}),n.subs({aa:0,ll:0}),flush=True)
drift={aa:3*A/8,ll:A/4,F:7*A*U/8}
print('cubic low drift residuals',[R(y.subs(drift)) for y in (m,n)],flush=True)
