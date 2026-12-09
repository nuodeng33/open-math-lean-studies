"""Rank test for the vertical W=s0=0 curve on the q-invertible z17 support."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx,fmpq_poly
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
def rd(F):
 T=F.to_dict(); db=max(e[0] for e in T)
 N=[bn**i%h for i in range(db+1)];D=[bd**i%h for i in range(db+1)]
 R=[rn**i%h for i in range(max(e[1] for e in T)+1)]
 Q=[(-b)**i%h for i in range(max(e[4] for e in T)+1)]
 kq=len(Q)-1;A=[a**i%h for i in range(kq+1)]
 out=Z.constant(0)
 for e,c in T.items():
  assert not any(e[i] for i in (3,5,6))
  out+=(N[e[0]]*D[db-e[0]]*R[e[1]]*A[kq-e[4]]*Q[e[4]]*J**e[2]*c)%h
 return out%h,db,kq
M=[]
for j in (19,18,15):
 row=K.from_dict(rows[j]); v=[]
 for k in ('b','r','q'):
  x,db,dq=rd(row.derivative(names.index(k)));v.append((x,db,dq))
 d=max(x[1] for x in v);e=max(x[2] for x in v)
 M.append([(u*bd**(d-i)*a**(e-j))%h for u,i,j in v])
 print('jacobian row',j,[k.degrees() for k in M[-1]],flush=True)
det = (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))%h
print('exact Jacobian determinant reduced degree',det.degrees(),len(det.to_dict()),flush=True)
dump((h.to_dict(),a.to_dict(),b.to_dict(),det.to_dict(),[[k.to_dict() for k in row]for row in M]),open('/tmp/mf25-resonance-compact-W-z17-jacobian.pkl','wb'))
