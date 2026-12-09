"""Finite q=q_H screen using b-pseudoremainders; tracks leading-coefficient guard."""
from pathlib import Path
from pickle import load,dump
from flint import ctx,fmpq_mpoly_ctx,fmpz_mod_mpoly_ctx
from sys import argv
ctx.threads=1
exec(Path(__file__).with_name('mf25-mixed-degree7-finite-norm.py').read_text().split('Z={')[0])
p=int(argv[1]) if len(argv)>1 else 0
if p:
 C0=fmpz_mod_mpoly_ctx.get(('b','r'),p)
 def conv(f):return C0.from_dict({tuple(map(int,k)):int(x.numerator)*pow(int(x.denominator),-1,p)%p for k,x in f.to_dict().items()})
else:
 C0=B
 def conv(f):return f
P=conv(P); g=conv(g)
X=C0.gen(0)
def lc(f,d):return C0.from_dict({(0,j):v for (k,j),v in f.to_dict().items() if k==d})
dP=P.degrees()[0]
assert dP==7
lp=lc(P,dP)
g=g*lp
print('leading b-coefficient',lp.factor(),flush=True)
def pseudo(f, content=True):
 while f and (d:=f.degrees()[0])>=dP:
  f=lp*f-X**(d-dP)*lc(f,d)*P
  if f and content:f=sat(f,lp)
 return f
def ev(f,m):
 f0=sum((base(c(f,2,k))*(-h0)**k*h1**(m-k) for k in range(f.degrees()[2]+1)),B.constant(0))
 return conv(f0)
Z={n:[ev(c(G[n],4,j),G[n].degrees()[2]) for j in (0,1)] for n in (15,18,19)}
print('row component b/r degrees',[(n,[(x.degrees() if x else None) for x in zz]) for n,zz in Z.items()],flush=True)
from itertools import combinations
mins=[]
R=None; saved={}
for i,j in combinations(Z,2):
 a,b=Z[i];c0,d=Z[j]
 f=pseudo(a*d-b*c0)
 print('minor',i,j,f.degrees() if f else None,flush=True)
 if not f:continue
 f=sat(f,g); saved[i,j]=f.to_dict(); mins.append(f)
 t0=P.resultant(f,'b')
 t0=sat(t0,g)
 R=t0 if R is None else R.gcd(t0)
 print('norm',t0.degrees(),'gcd',R.degrees(),flush=True)
 if R.total_degree()==0:break
assert R
if len(mins)>1 and R.total_degree()>0:
 for offset in (2,7):
  trial=pseudo(sum((offset**k*f for k,f in enumerate(mins)),C0.constant(0)))
  if not trial:continue
  nr=sat(P.resultant(sat(trial,g),'b'),g)
  R=R.gcd(nr)
  print('mixed norm intersection',offset,R.degrees(),flush=True)
  if R.total_degree()==0:break
print('r-factor degrees',[(f.degrees(),e) for f,e in R.factor()[1]],flush=True)
dump((P.to_dict(),g.to_dict(),saved,R.to_dict()),(root/f'mf25-mixed-degree7-finite-pseudonorm-{p}.pkl').open('wb'))
