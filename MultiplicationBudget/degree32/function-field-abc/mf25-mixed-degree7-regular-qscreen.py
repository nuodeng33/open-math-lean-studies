"""Screen P7 chart with E23 l-pivot H nonzero; separate H1=0 chart."""
from pickle import load,dump
from pathlib import Path
from sys import argv
from flint import ctx,fmpz_mod_mpoly_ctx,fmpq_mpoly_ctx
from itertools import combinations
ctx.threads=1
exec(Path(__file__).with_name('mf25-mixed-degree7-finite-norm.py').read_text().split('Z={')[0])
p=int(argv[1]) if len(argv)>1 else 65537
if p:
 A=fmpz_mod_mpoly_ctx.get(('b','r','q'),p)
 def cv(f):
  return A.from_dict({tuple(map(int,x[:3])):int(a.numerator)*pow(int(a.denominator),-1,p)%p for x,a in f.to_dict().items()})
else:
 A=fmpq_mpoly_ctx.get(('b','r','q'))
 def cv(f):return A.from_dict({tuple(map(int,x[:3])):a for x,a in f.to_dict().items()})
def lift0(f):return C.from_dict({k+(0,0,0):a for k,a in f.to_dict().items()})
def prim0(f,g0):
 if not f:return f
 while (h:=f.gcd(g0)).total_degree()>0:f=f//h
 return f
PP=cv(lift0(P)); guard0=cv(guard); HH=cv(lift0(h1)); g=guard0*HH
K1=cv(c(K,2,1))
rows={n:prim0(HH*cv(c(v,4,0))-K1*cv(c(v,4,1)),g) for n,v in G.items() if n!=23}
print('original q-regular rows',[(n,v.degrees()) for n,v in rows.items()],flush=True)
# Common zeros with H1=0 are kept as a separate finite chart.
print('H1-zero r support degree',PP.resultant(HH,'b').degrees(),flush=True)
Z={}
nr=None
for i,j in combinations(rows,2):
 F=prim0(rows[i].resultant(rows[j],'q'),g)
 print('pair q resultant',i,j,F.degrees() if F else None,flush=True)
 if not F:continue
 F=F%PP
 if not F:continue
 Z[i,j]=F.to_dict()
 t=prim0(PP.resultant(F,'b'),g)
 nr=t if nr is None else nr.gcd(t)
 print('necessary rank locus: r degree',t.degrees(),'common',nr.degrees(),flush=True)
 if nr.total_degree()==0:break
if nr:
 print('factor degrees',[(f.degrees(),e) for f,e in nr.factor()[1]],flush=True)
 dump((PP.to_dict(),g.to_dict(),Z,nr.to_dict()),(root/f'mf25-mixed-degree7-regular-qscreen-{p}.pkl').open('wb'))
