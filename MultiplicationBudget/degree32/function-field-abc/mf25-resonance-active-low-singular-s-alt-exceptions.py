"""Restrict the alternate completed low inverse to the degree-(2,4) locus."""
from pathlib import Path
from pickle import load,dump
from itertools import combinations
s=Path(__file__).with_name('mf25-resonance-active-low-singular-project.py').read_text()
exec(s[:s.index('print(')])
names0,W0,j1,j0,P,UV=load(open('/tmp/mf25-resonance-active-low-singular-s-loss-components.pkl','rb'))
def ext(x):
 return K.from_dict({k+(0,):v for k,v in x.items()})
P=ext(P)
def rnorm(tag,forms,G):
 T=None;rows={}
 for i,Z0 in enumerate(forms):
  if not Z0:continue
  z=sat(Z0,G)
  assert z.degrees()[4]==0
  X=sat(P.resultant(z,'b'),G)
  if not X:continue
  T=X if T is None else T.gcd(X)
  rows[i]=z.to_dict()
  print(tag,'norm',X.degrees(),T.degrees(),flush=True)
  if T.total_degree()==0:break
 assert T is not None
 print(tag,'r factors',[(f.degrees(),e,str(f) if f.total_degree()<12 else '') for f,e in T.factor()[1]],flush=True)
 dump((P.to_dict(),G.to_dict(),rows,T.to_dict()),open(f'/tmp/mf25-resonance-active-low-singular-s-alt-{tag}.pkl','wb'))
# The alternate low l augmentation has two affine coefficients.
rnorm('s-lost',[ext(o) for o in UV['l']],ext(W0)*ext(j1))
def pair(X,Y):return c(X,'g',1)*c(Y,'g',0)-c(X,'g',0)*c(Y,'g',1)
rnorm('t-lost',[t1,sat(t0.resultant(pair(R[23],R[19]),'q'),guard)],guard)
if 't-only' in argv:raise SystemExit(0)
raw=[c(Z[18],'g',j) for j in (1,0)]+[pair(Z[i],Z[j]) for i,j in combinations((23,19,15),2)]
g0=guard*t1
rr=[sat(X,g0) for X in raw if X]
S0=[]
for a,b in combinations(rr,2):
 x=sat(a.resultant(b,'q'),g0)
 if x:S0.append(x)
rnorm('g-lost',S0,g0)
