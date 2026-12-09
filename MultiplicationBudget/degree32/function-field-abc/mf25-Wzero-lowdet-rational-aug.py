"""Evaluate the completed-low augmentation along its rational D=0 locus."""
from pathlib import Path
from pickle import load,dump
from sys import argv
gsrc=Path(__file__).with_name('mf25-resonance-active-Wzero-generate.py').read_text()
exec(gsrc[:gsrc.index("print('s-free low determinant")])
src=Path(__file__).with_name('mf25-Wzero-z-field-freeze.py').read_text()
exec(src[:src.index('free=argv')])
def uz(P):return fmpq_poly(P)
f,e=load(open(f'/tmp/mf25-Wzero-lowdet-rational-shape-{free}.pkl','rb'))[0]
def fg(i):
 c={k:v for (k,j),v in f.items() if j==i}
 return fmpq_poly([c.get(j,0) for j in range(max(c,default=-1)+1)])
gr=Q(-fg(0),fg(1))
rr=uz([1,0,-1])/3;br=Q(uz([-2,4,-26,10,-11,1]),18*uz([4,-1,1]))
def ev(A):
 T={}
 for (i,j,k,s,q,t,T0),v in A.to_dict().items():
  assert not any((q,t,T0))
  T.setdefault(s,{}).setdefault((i,k),{})[j]=v
 out={}
 for s,X in T.items():
  x=Q()
  for (i,k),p in X.items():
   a=Q(uz([p.get(j,0) for j in range(max(p)+1)])(rr))
   for _ in range(i):a=a*br
   for _ in range(k):a=a*gr
   x=x+a
  if x:out[s]=x
 return out
assert not ev(D)
Au={k:ev(v) for k,v in N.items()}
for k,x in Au.items():print(k,{j:v.deg() for j,v in x.items()},flush=True)
for k,x in Au.items():
 if not x.get(1):continue
 r=-x.get(0,Q())/x[1]
 assert r
 for j,Y in Au.items():assert not (Y.get(0,Q())+r*Y.get(1,Q()))
 print('unit generic augmentation',k,'s degrees',r.deg(),flush=True)
 break
else:raise AssertionError('all augmentations lose s')
dump((free,f,gr.data(),k,r.data(),{n:{i:x.data() for i,x in D.items()} for n,D in Au.items()}),open(f'/tmp/mf25-Wzero-lowdet-rational-aug-{free}.pkl','wb'))
