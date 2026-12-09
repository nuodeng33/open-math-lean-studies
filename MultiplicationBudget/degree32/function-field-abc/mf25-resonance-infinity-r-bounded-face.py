from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(('U','V'))
u,v=K.gens()
for k in (1,2):
 P=[]
 for j in (19,18,15):
  F=rows[j];M=max(r-k*J-q for b,r,J,_,q,*_ in F)
  D={}
  for (b,r,J,_,q,*_),a in F.items():
   if r-k*J-q==M:
    assert b==0
    D[J,q]=D.get((J,q),0)+a
  A=K.from_dict(D)
  for x in (u,v):
   while A%x==0:A=A//x
  c,f=A.factor();print(k,j,M,[str(g) for g,m in f],flush=True)
  P.append(A)
 print('linear forced roots',k,flush=True)
 for A in P[0].factor()[1]:
  for B in P[1].factor()[1]:
   f,g=A[0],B[0]
   assert f.degrees()==(1,0) and g.degrees()==(0,1)
   U=-f.to_dict().get((0,0),0)/f.to_dict()[1,0]
   V=-g.to_dict().get((0,0),0)/g.to_dict()[0,1]
   print('U,V:',U,V,'H15 vanishes:',not P[2](U,V),flush=True)
