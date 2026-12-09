"""Specialize the original W=0 coordinates over the cubic residue field (no z extension)."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx, fmpq_poly,ctx
from itertools import combinations
ctx.threads=1
names,W,D,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,_,rows,s1,s0,t1,t0=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);Z=fmpq_mpoly_ctx.get(('r','J0','q'));r,J,q=Z.gens()
R0=[-4,9,-6,3]; C=fmpq_poly(R0);c=Z.from_dict({(i,0,0):v for i,v in enumerate(R0)})
W=K.from_dict(W)
def br(F,n):
 d={e[1]:a for e,a in F.to_dict().items() if e[0]==n}
 return fmpq_poly([d.get(i,0) for i in range(max(d,default=0)+1)])%C
x=br(W,2);y=br(W,1);z=br(W,0)
assert x and not (y*y-4*x*z)%C
d,u,v=(2*x).xgcd(C)
assert d.degree()==0
bp=((-y*u)/d[0])%C
b=Z.from_dict({(i,0,0):v for i,v in enumerate(bp)})
def powers(x,n):
 p=[Z.constant(1)]
 for i in range(n):p.append(p[-1]*x%c)
 return p
def rd(F):
 D=F.to_dict()
 if not D:return Z.constant(0)
 B=powers(b,max(k[0] for k in D));R=powers(r,max(k[1] for k in D))
 out=Z.constant(0)
 for e,a in D.items():
  assert not any(e[i] for i in (3,5,6))
  out+=(B[e[0]]*R[e[1]]*J**e[2]*q**e[4]*a)%c
 return out%c
print('original cubic repeated b root',bp,flush=True)
assert not rd(W)
print('S0 on cubic',rd(K.from_dict(s0)).degrees(),flush=True)
Q=[];M=[]
for j in (19,18,15):
 f=K.from_dict(rows[j]);D=rd(f)
 Q.append(D)
 print('high row',j,D.degrees(),len(D.to_dict()),flush=True)
 M.append([rd(f.derivative(i)) for i in (0,1)])
mins=[(M[i][0]*M[j][1]-M[i][1]*M[j][0])%c for i,j in combinations(range(3),2)]
print('cubic normal minors',[(m.degrees(),len(m.to_dict())) for m in mins],flush=True)
dump((R0,list(bp),[x.to_dict() for x in Q],[x.to_dict() for x in mins]),open('/tmp/mf25-resonance-compact-W-cubic-source.pkl','wb'))
