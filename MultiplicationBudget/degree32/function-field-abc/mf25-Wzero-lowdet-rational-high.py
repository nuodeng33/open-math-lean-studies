"""Exact high rows on the W=0,D=0 rational graph with free a."""
from pathlib import Path
from pickle import load,dump
from sys import argv
a=Path(__file__).with_name('mf25-Wzero-lowdet-rational-aug.py').read_text()
exec(a[:a.index('assert not ev(D)')])
_,_,_,pivot,r,_=load(open(f'/tmp/mf25-Wzero-lowdet-rational-aug-{free}.pkl','rb'))
def val(x):return Q(*map(uz,x))
s0=val(r)
def at(A):
 x=ev(A)
 return x.get(0,Q())+s0*x.get(1,Q())
T=[[at(x) for x in row] for row in M]
B=[row[:6]+[-row[-1],Q()] for row in T]
B[2]=[Q(1)]+[Q() for _ in range(6)]+[Q(1)]
for j in range(6):
 k=next(i for i in range(j,6) if B[i][j])
 if k!=j:B[k],B[j]=B[j],B[k]
 d=B[j][j];B[j]=[v/d for v in B[j]]
 for i in range(6):
  if i!=j and (c0:=B[i][j]):B[i]=[x-c0*y for x,y in zip(B[i],B[j])]
V=dict(zip(nn,[w[6:] for w in B]))
for row in T:
 t0,t1=row[-1],Q()
 for x,(a0,a1) in zip(row[:-1],V.values()):
  t0=t0+x*a0;t1=t1+x*a1
 assert not t0 and not t1
def ad(A,B):
 R=A.copy()
 for k,a in B.items():
  v=R.get(k,Q())+a
  if v:R[k]=v
  else:R.pop(k,None)
 return R
def mul(A,B):
 R={}
 for i,a in A.items():
  for j,b in B.items():
   if a and b:R=ad(R,{tuple(x+y for x,y in zip(i,j)):a*b})
 return R
S={k:{(0,0,0):v[0],(1,0,0):v[1]} for k,v in V.items()}
for k,x in O.items():S[k]={(0,0,0):at(x)/at(W)}
U={}
for n,Y in hi.items():
 acc={}
 for a,c0 in read(Y):
  co=Q(uz([c0.to_dict().get(tuple(a.get(n,0) for n in names),0)]))
  if not co:continue
  for _ in range(a['b']):co=co*br
  for _ in range(a['r']):co=co*Q(rr)
  v={(0,a['q'],a['t']):co}
  for j,Z in S.items():
   for _ in range(a[j]):v=mul(v,Z)
  acc=ad(acc,v)
 print(n,'term keys',sorted(acc),flush=True)
 U[n]=acc
U['freeze']= {(0,0,0):V['F'][0],(1,0,0):V['F'][1]}
dump((free,s0.data(),{n:{i:v.data() for i,v in D.items()} for n,D in U.items()}),open(f'/tmp/mf25-Wzero-lowdet-rational-high-{free}.pkl','wb'))
