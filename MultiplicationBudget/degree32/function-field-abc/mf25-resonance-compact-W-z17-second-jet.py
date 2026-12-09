"""Conormal second-jet obstruction for a nonvertical lift of the z17 curve."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
names,W,D,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,_,rows,s1,s0,t1,t0=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
A,B,Bd0,P,H=load(open('/tmp/mf25-resonance-compact-W-param-projection.pkl','rb'))
Z=fmpq_mpoly_ctx.get(('z','J0','q'));z,J,q=Z.gens()
K=fmpq_mpoly_ctx.get(names)
a,b,bd,h=map(Z.from_dict,(A,B,Bd0,H))
assert h.degrees()==(17,0,0)
bn=z**5-11*z**4+10*z**3-26*z*z+4*z-2
rn=(1-z*z)/3
raw=[K.from_dict(rows[i]) for i in (19,18,15)]
Bmax=max(F.degrees()[0] for F in raw)
Qmax=max(F.degrees()[4] for F in raw)
Rmax=max(F.degrees()[1] for F in raw)
def powers(x,m):
 L=[Z.constant(1)]
 for _ in range(m):L.append(L[-1]*x%h)
 return L
Bn,Bd,Rn,AN,BN=(powers(x,m) for x,m in ((bn,Bmax),(bd,Bmax),(rn,Rmax),(a,Qmax),(-b,Qmax)))
def rd(F):
 out=Z.constant(0)
 for e,c in F.to_dict().items():
  assert not any(e[i] for i in (3,5,6))
  out+=(Bn[e[0]]*Bd[Bmax-e[0]]*Rn[e[1]]*AN[Qmax-e[4]]*BN[e[4]]*J**e[2]*c)%h
 return out%h
idx=[names.index(s) for s in ('b','r','q')]
def cross(u,v):
 return [(u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3])%h for i in range(3)]
def choose(V):
 for i,j in combinations(range(3),2):
  x=cross(V[i],V[j])
  if any(x):return x,i,j
 raise ValueError('rank below two')
def dot(u,v):
 return sum((x*y%h for x,y in zip(u,v)),Z.constant(0))%h
dF=[[f.derivative(i) for i in idx] for f in raw]
M=[[rd(x) for x in row] for row in dF]
v,i0,i1=choose(M)
L,j0,j1=choose(list(zip(*M)))
print('rank-two witness rows/cols',i0,i1,j0,j1, 'normal tangent degrees',[x.degrees() for x in v],flush=True)
assert all(not dot(m,v) for m in M)
assert all(not dot(m,L) for m in zip(*M))
W0=K.from_dict(W)
gradW=[rd(W0.derivative(i)) for i in idx]
print('first derivative W along tangent',dot(gradW,v).degrees(),flush=True)
hv=[]
for n,row in enumerate(dF):
 r=Z.constant(0)
 for i,x in enumerate(row):
  for j,k in enumerate(idx):
   if v[i] and v[j]:r+=(rd(x.derivative(k))*v[i]*v[j])%h
 hv.append(r%h)
 print('Hessian contraction',n,hv[-1].degrees(),flush=True)
o=dot(L,hv)
print('second jet exact obstruction',o.degrees(),len(o.to_dict()),flush=True)
dump((h.to_dict(),a.to_dict(),b.to_dict(),o.to_dict(),[x.to_dict() for x in v],[x.to_dict() for x in L]),open('/tmp/mf25-resonance-compact-W-z17-second-jet.pkl','wb'))
