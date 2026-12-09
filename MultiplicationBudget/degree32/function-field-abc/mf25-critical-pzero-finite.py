from pickle import load
from pathlib import Path
from sympy import symbols,Poly
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
b,q,F=symbols('b q F')
eq,proj=load(Path('/tmp/mf25-critical-pzero-finite-proj.pkl').open('rb'))
R=fmpq_mpoly_ctx.get(('b','q'))
def co(x):
 return R.from_dict({k:fmpq(int(c.p),int(c.q)) for k,c in Poly(x,b,q,domain='QQ').terms()})
W=co(b*(12*b*b+1)*(2880*b**6-1712*b**4+2556*b**2+63))
def sat(x,w):
 while (d:=x.gcd(w)).total_degree()>0:x=x//d
 return x
G=[sat(co(z),W) for z in proj]
print('guarded b,q degrees',[f.degrees() for f in G],flush=True)
h=fmpq_poly()
for x,y in combinations(sorted(G,key=lambda z:z.total_degree()),2):
 Z=x.resultant(y,'q')
 if not Z:continue
 co=[0]*(int(Z.degrees()[0])+1)
 for (i,j),c in Z.to_dict().items():
  assert j==0;co[int(i)]=c
 h=h.gcd(fmpq_poly(co))
 print('running b degree',h.degree(),flush=True)
 if h.degree()==0:break
W=fmpq_poly([0,1])*fmpq_poly([1,0,12])*fmpq_poly([63,0,2556,0,-1712,0,2880])
while (g:=h.gcd(W)).degree()>0:h=h//g
print('exact guarded b support',h.factor(),flush=True)
assert h.degree()==0
