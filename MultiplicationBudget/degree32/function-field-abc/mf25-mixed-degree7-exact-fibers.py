"""Exact saturation of q=q_H b-fibers over each r residue field."""
from pickle import load,dump
from flint import fmpq_poly,fmpq_mpoly_ctx,ctx
ctx.threads=1
P,G,M,R=load(open('/tmp/mf25-mixed-degree7-finite-pseudonorm-0.pkl','rb'))
Z=fmpq_mpoly_ctx.get(('b','r'))
rs=Z.from_dict(R).factor()[1]
def univ(coeff):
 return fmpq_poly([coeff.get(j,0) for j in range(max(coeff,default=0)+1)])
def trim(H):
 while H and not H[-1]:H.pop()
 return H
out=[]
for f,mul in rs:
 assert f.degrees()[0]==0
 fr=univ({int(j):a for (i,j),a in f.to_dict().items()})
 def spec(D):
  v={}
  for (i,j),a in D.items():v.setdefault(int(i),{})[int(j)]=a
  return trim([univ(v.get(i,{}))%fr for i in range(max(v,default=0)+1)])
 def inv(x):
  a,b,c=x.xgcd(fr);assert a.degree()==0
  return (b/a[0])%fr
 def divrem(A,B):
  A=A[:];k=len(B)-1;ibi=inv(B[-1]);q=[]
  if len(A)>=len(B):q=[fmpq_poly() for _ in range(len(A)-k)]
  while len(A)>=len(B):
   j=len(A)-len(B);t=(A[-1]*ibi)%fr;q[j]=t
   for i,b0 in enumerate(B):A[j+i]=(A[j+i]-t*b0)%fr
   trim(A)
  return trim(q),A
 def gcd(A,B):
  while B:A,B=B,divrem(A,B)[1]
  return A
 h=spec(P)
 if len(h)!=8:
  print('leading guard zero',fr.degree(),str(fr),flush=True)
  continue
 for v in M.values():
  h=gcd(h,spec(v))
  if len(h)<=1:break
 len0=len(h)-1
 if len(h)>1:
  g=spec(G)
  while len(c:=gcd(h,g))>1:
   h,check=divrem(h,c);assert not check
 if len(h)>1:
  h=[(a*inv(h[-1]))%fr for a in h]
  out.append(([x for x in fr],[[x for x in a] for a in h]))
 print('r degree',fr.degree(),'norm multiplicity',mul,'b before/after guard',len0,len(h)-1,flush=True)
 if len(h)>1:print('surviving r and b polys:',fr,h,flush=True)
print('remaining b-fiber degrees',[(len(g)-1,len(h)-1) for g,h in out],flush=True)
dump(out,open('/tmp/mf25-mixed-degree7-exact-fibers.pkl','wb'))
