"""Apply the necessary prefix identity as an affine fifth low equation."""
from pathlib import Path
from pickle import load,dump
from sys import argv
from itertools import combinations
from flint import ctx,fmpq_mpoly_ctx,fmpz_mod_mpoly_ctx
ctx.threads=1
head=Path(__file__).with_name('mf25-critical-pone-finite-project.py').read_text()
exec(head[:head.index('from itertools import combinations')])
AA,_=load((root/'mf25-cubic-frozen-critical-low-p1.pkl').open('rb'))
_,_,H9=load((root/'mf25-mixed-off-common-prefix-data.pkl').open('rb'))
from sympy.polys.fields import field
from sympy.polys.domains import QQ
L,b0,r0=field('b,r',QQ)
def val(pair):
 def a(d):return L(L.ring.from_dict({tuple(map(int,k)):QQ(int(x.numerator),int(x.denominator)) for k,x in d.items()}))
 return a(pair[0])/a(pair[1])
h9=val(H9)
G0=3*val(AA[3][0])+6*h9*val(AA[0][0])
G1=3*val(AA[3][1])+6*h9*val(AA[0][1])-1
def cv0(d):return B.from_dict({tuple(map(int,k)):fmpq(int(x.numerator),int(x.denominator)) for k,x in d.items()})
A0,B0,A1,B1=[cv0(x) for y in (G0,G1) for x in (y.numer,y.denom)]
assert sat(B0,cv(W)*cv(P)).total_degree()==0 and sat(B1,cv(W)*cv(P)).total_degree()==0
U0,U1=lift(A0*B1),lift(A1*B0)
g1=U0.gcd(U1)
U0,U1=U0//g1,U1//g1
print('prefix affine degrees',U0.degrees(),U1.degrees(),flush=True)
Z0={n:sat(U1*c(v,4,0)-U0*c(v,4,1),guard*U1) for n,v in G.items()}
print('with original prefix',[(n,v.degrees()) for n,v in Z0.items()],flush=True)
dump((guard.to_dict(),U0.to_dict(),U1.to_dict(),{i:v.to_dict() for i,v in Z0.items()},
      {i:v.to_dict() for i,v in G.items()}),(root/'mf25-critical-prefix-project-exact-rows.pkl').open('wb'))
p=int(argv[1]) if len(argv)>1 else 65537
if p:
 D=fmpz_mod_mpoly_ctx.get(('b','r','q'),p)
 def c0(v):return D.from_dict({k[:3]:int(a.numerator)*pow(int(a.denominator),-1,p)%p for k,a in v.to_dict().items()})
else:
 D=fmpq_mpoly_ctx.get(('b','r','q'))
 def c0(v):return D.from_dict({k[:3]:a for k,a in v.to_dict().items()})
G2=c0(guard*U1)
X={n:c0(v) for n,v in Z0.items()}
out={}
cg=None
for u,v in combinations(X,2):
 z=sat(X[u].resultant(X[v],'q'),G2)
 if not z:
  print('pair has common q factor',u,v,flush=True);continue
 out[u,v]=z.to_dict()
 cg=z if cg is None else cg.gcd(z)
 print('pair, resultant degrees, common degree',u,v,z.degrees(),cg.degrees(),flush=True)
print('prefix common support',[(x.degrees(),e) for x,e in cg.factor()[1]],flush=True)
dump((c0(guard).to_dict(),c0(U0).to_dict(),c0(U1).to_dict(),out,cg.to_dict()),(root/f'mf25-critical-prefix-projected-{p}.pkl').open('wb'))
