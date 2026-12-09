from pickle import load
from sympy import symbols,Matrix,Rational,expand,factor,cancel,Poly
from itertools import combinations
from functools import reduce
source,lo,hi,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
x={n:symbols(n) for n in source}
b,h,k,a,l,i,u,v,F,q,t=[x[n] for n in ('b','h','k','a','l','i','u','v','F','q','t')]
def P(terms):
 return expand(sum(Rational(str(c))*reduce(lambda a,b:a*b,(x[n]**int(d) for n,d in zip(source,e) if d),1) for e,c in terms.items()).subs({x['p']:0,x['r']:1,x['A']:0,x['U']:0,x['nu']:0,x['J0']:1,F:1}))
A=Matrix([[P(lo[j]).coeff(H) for H in (h,k)] for j in (9,5)])
W=factor(A.det());Z=A.inv()*Matrix([-P(lo[j]).subs({h:0,k:0}) for j in (9,5)])
print('W',W,'h/k',list(map(factor,Z)),flush=True)
T=[cancel(P(lo[j]).subs({h:Z[0],k:Z[1]})) for j in (6,11,7,3,'prefix')]+[cancel(P(R10).subs({h:Z[0],k:Z[1]}))]
vv=(a,l,i,u,v)
# Clear denominators one row at a time; denote variable-independent RHS by a constant column.
mat=Matrix([[factor(expand(f.as_numer_denom()[0]).coeff(j))for j in vv]+[factor(f.as_numer_denom()[0].subs(dict.fromkeys(vv,0)))] for f in T])
assert expand(mat.det()-384*(12*b**2+1)**3*(40*b**4+9))==0
assert Poly(40*b**2+9,b).is_irreducible
print('low rank augmented det',factor(mat.det()),flush=True)
print('matrix',mat,flush=True)
from sympy import gcd,sqrt,QQ,Poly
b0=sqrt(-3)/6;C=QQ.algebraic_field(b0);j0=x['J0']
def raw(terms):
 return expand(sum(Rational(str(c))*reduce(lambda a,b:a*b,(x[n]**int(d) for n,d in zip(source,e) if d),1) for e,c in terms.items()).subs({x['p']:0,x['r']:1,x['A']:0,x['U']:0,x['nu']:0}))
O=Matrix([[raw(lo[j]).coeff(x[n]) for n in ('u','v','F')] for j in (11,7,3,'prefix')])
G=reduce(gcd,[O[list(k),:].det() for k in combinations(range(4),3)])
assert G and G.is_number
print('zero odd slots gcd',factor(G),flush=True)
def ev(P):return Poly(P.subs(b,b0),h,k,j0,a,l,i,u,v,F,domain=C).as_expr()
R=Matrix([[ev(raw(lo[n]).coeff(j)) for j in (h,k,j0)] for n in (9,5)])
print('W0 odd matrix',R,flush=True)
assert R.rank()==2
nn=R.nullspace()[0]
assert nn[2]==0 and nn[0]
pt={h:nn[0],k:nn[1],j0:0}
MM=Matrix([[ev(raw(D).subs(pt).expand().coeff(z)) for z in (a,l,i,u,v,F)] for D in [lo[6],lo[11],lo[7],lo[3],lo['prefix'],R10]])
assert ev(MM.det())
print('W0 nonzero odd amplitude homogeneous determinant',ev(MM.det()),flush=True)
