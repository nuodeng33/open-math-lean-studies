"""Compare next-weight equations under the verified first odd drift (A=0 scout)."""
import sympy as S
from pickle import load
from functools import reduce
from operator import mul
n,L,Q,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
X=S.symbols(' '.join(n))
d=dict(zip(n,X));q,t,p,r,b,h,k,a,l,i,u,v,A,U,F,nu,J0=X
x,y=S.symbols('x y')
def read(D):
 return sum((S.Rational(int(c.numerator),int(c.denominator))*reduce(mul,[z**j for z,j in zip(X,ix)],S.Integer(1)) for ix,c in D.items()),S.Integer(0))
shift={A:0,h:h+3*U/8,k:k+p*U/4,J0:J0+r*U/8,u:u+a*U/4,v:v+x*l*U}
for n0,D in [*L.items(),*Q.items()]:
 ff=S.expand(read(D).subs(shift,simultaneous=True))
 u0=S.factor(ff.coeff(U,1))
 print(n0,'drift residue',u0,flush=True)
shift[v]=v+l*U/8
rho=read(R10).subs(A,0)
low6=read(L[6]).subs(A,0)
even18=read(Q[18]).subs(A,0)
modes=S.Matrix([[expr.coeff(z) for z in (a,l,i)] for expr in (S.expand(low6),S.expand(rho),S.expand(even18))])
for n0,D in [(7,L[7]),(3,L[3]),(15,Q[15])]:
 ff=S.expand(read(D).subs(shift,simultaneous=True)).coeff(U,1)
 v0=S.Matrix([ff.coeff(z) for z in (a,l,i)])
 Y=[S.factor(w) for w in modes.T.inv()*v0]
 print('combination low6,rho,high18',n0,Y,flush=True)
