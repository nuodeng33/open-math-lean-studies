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
# W is the quadratic in b already read above; verify its discriminant globally.
_,d,p,n,u=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
d,P,Q,U=map(K.from_dict,(d,p,n,u))
assert P%W==0 and Q%d==0
P=P//W;Q=Q//d
def bcoef(F,n):return K.from_dict({(0,e[1],e[2],e[3],e[4],e[5],e[6]):v for e,v in F.to_dict().items() if e[0]==n})
rG=K.gens()[1];Lg=3*rG**3-6*rG**2+9*rG-4
D=bcoef(W,1)**2-4*bcoef(W,2)*bcoef(W,0)
q0,tr=divmod(D,(1-3*rG)*Lg**2)
assert not tr and q0.total_degree()==0
print('W discriminant scalar',q0,'leading coefficient at cubic unit',x,flush=True)
print('norm(1−3r) from degree3 cubic', 9*C(fmpq_poly([1])[0]/3),flush=True)
def quad(f):
 return [rd(f.derivative(0).derivative(0)/2),
         rd(f.derivative(0).derivative(1)),
         rd(f.derivative(1).derivative(1)/2)]
WQ=quad(W);assert WQ[0]
print('W homogeneous normal quadratic coeffs',WQ,flush=True)
o={}
for lbl,f in [('P',P),('Q',Q),('s0',U)]+[(str(k),K.from_dict(rows[k])) for k in (19,18,15)]:
 A=quad(f)
 tied=all(not (a*WQ[0]-A[0]*w)%c for a,w in zip(A,WQ))
 print(lbl,'exact quadratic coeff degrees',[(u.degrees(),len(u.to_dict())) for u in A],
      'proportional W',tied,flush=True)
 o[lbl]=[p.to_dict() for p in A]
 if tied and A[0]:
  norm=c.resultant(A[0],'r')
  print(lbl,'proportional scalar norm factors',[(p.degrees(),e) for p,e in norm.factor()[1]],flush=True)
dump((R0,[x.to_dict() for x in WQ],o),open('/tmp/mf25-resonance-compact-W-cubic-normal-quadrics.pkl','wb'))
