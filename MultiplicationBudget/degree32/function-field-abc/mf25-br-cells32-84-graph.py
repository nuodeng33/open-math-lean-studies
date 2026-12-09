from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
V=fmpq_mpoly_ctx.get(('X','Y','h','k'));X,Y,h,k=V.gens()
D=load(open('/tmp/mf25-br-cells32-84-repivot.pkl','rb'))
for cell,p0 in [(32,(fmpq(-1,24),fmpq(-27,4))),(84,(fmpq(-153,512),fmpq(4,3)))]:
 P={j:V.from_dict(F)for j,(e,F)in D[cell][0].items()}
 p=(*p0,0,0);S,T,A=map(P.get,('s0','guard','qpivot'))
 B=(S-A)//k
 assert S-A==k*B
 print(cell,'constant B',B(*p),flush=True)
 assert S(*p)==T(*p)==A(*p)==0
 if cell==84:
  assert B(*p)!=0
  continue
 _,_,M,E0=D[cell][1][2]
 E=V.from_dict(E0)
 assert V.from_dict(M)(*p)!=0 and E(*p)==0
 for n,F in [('S',S),('E',E),('B',B)]:
  axis=F.compose(V.constant(p0[0]),(3*k-27)/4,V.constant(0),k)
  print(n,'on proposed h=0 graph',str(axis)[:280],flush=True)
  assert not axis
 s,t=[S.derivative(i)(*p)for i in (0,1)];a,b=[E.derivative(i)(*p)for i in (0,1)];det=s*b-t*a
 Hj,Ej=S.derivative(2)(*p),E.derivative(2)(*p)
 X1=t*Ej-b*Hj;Y1=a*Hj-s*Ej
 jet=B.derivative(2)(*p)*det+B.derivative(0)(*p)*X1+B.derivative(1)(*p)*Y1
 print('B implicit h derivative numerator',jet,flush=True)
 assert jet!=0 and det!=0
