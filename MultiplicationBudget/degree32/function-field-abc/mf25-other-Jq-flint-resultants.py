from pickle import load,dump
from flint import fmpq, fmpq_mpoly_ctx, ctx
from itertools import combinations
ctx.threads=1
V=fmpq_mpoly_ctx.get(('r','b'));x,y=V.gens()
_,L,_=load(open('/tmp/mf25-tropical-other-pairs-guard-leading.pkl','rb'))
row=next(r for r in L if r[0]==22)
assert row[3]==[[0,1],[1,0],[0,0],[0,0]]
F=[V.from_dict({e:fmpq(c)for e,c in W})for W in sorted(row[5],key=len)]
def fac(F):return [(str(g) if g.total_degree()<30 else g.degrees(),m)for g,m in F.factor()[1]]
O={}
for j in ('b','r'):
 G=V.constant(0)
 for a,b in [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]:
  R=F[a].resultant(F[b],j)
  G=G.gcd(R)
  print(j,a,b,'resultant',R.degrees(),'common',fac(G)if G else 'zero',flush=True)
  if G.total_degree()==0:break
 O[j]=G.to_dict()
dump(O,open('/tmp/mf25-other-Jq-flint-resultants.pkl','wb'))
from sympy import symbols,Poly,QQ,groebner
r,b,t=symbols('r b t')
C=3*r**3-6*r**2+9*r-4
B=groebner([C]+[Poly.from_dict({e:QQ(str(c)) for e,c in f.to_dict().items()},r,b,domain=QQ).as_expr()for f in F[:4]],b,r,domain=QQ,order='lex')
print('cubic exact fiber', [p.as_expr()for p in B.polys],flush=True)
from sympy import CRootOf, factor_list
alpha=CRootOf(C,r,0)
print('cubic b fiber over cubic field',factor_list(B.polys[0].as_expr().subs(r,alpha),b,extension=alpha),flush=True)
