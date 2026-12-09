"""Finite support left by loss of all usable affine high pivots."""
from flint import ctx,fmpq_mpoly_ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
mode=argv[1] if len(argv)>1 else 'k'
def sat(X,g):
 while X and (d:=X.gcd(g)).total_degree()>0:X=X//d
 return X
def project(tag,A,rows,G):
 out=None;used=[]
 for X in sorted(rows,key=lambda x:(x.degrees()[1],x.degrees()[0])):
  y=sat(A.resultant(X,'g'),G)
  if not y:continue
  out=y if out is None else out.gcd(y)
  print(tag,'z norm/gcd',y.degrees(),out.degrees(),flush=True)
  used.append(X)
  if out.total_degree()==0:break
 assert out
 print(tag,'exact z factors',[(p.degrees(),m,str(p) if p.total_degree()<10 else '') for p,m in out.factor()[1]],flush=True)
 dump((names,A.to_dict(),G.to_dict(),{j:X.to_dict() for j,X in enumerate(rows)},out.to_dict()),open(f'/tmp/mf25-Wzero-high-s-loss-vertical-{mode}-{tag}.pkl','wb'))
for tag in ['q23s','q23i']:
 names,_,G0,R,_,S=load(open(f'/tmp/mf25-Wzero-high-s-loss-active-{mode}-{tag}.pkl','rb'))
 K=fmpq_mpoly_ctx.get(names);G=K.from_dict(G0)
 A=sat(K.from_dict(R),G)
 Y=[K.from_dict(x) for pair in S.values() for x in pair]
 project(tag,A,[x for x in Y if x],G)
names,G0,X=load(open(f'/tmp/mf25-Wzero-high-s-loss-doubleq-{mode}.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);G=K.from_dict(G0)
Y=sorted([K.from_dict(x) for x in X if x],key=lambda x:(x.degrees()[1],x.degrees()[0]))
project('doubleq',Y[0],Y[1:],G)
