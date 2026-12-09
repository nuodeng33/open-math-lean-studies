from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
D=load(open('/tmp/mf25-tropical-br-ratio2-q-pole-windows.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','U','u','v'));x,U,u,v=K.gens()
p=(fmpq(-1,6),fmpq(-592,189),0,0)
def cf(F,j):return K.from_dict({e:w for e,w in F.to_dict().items()if e[j]==0})
def strip(F):
 E=F.to_dict();powers=[min(e[i]for e in E)for i in (2,3)]
 return powers,K.from_dict({(i,j,k-powers[0],l-powers[1]):c for (i,j,k,l),c in E.items()})
out={}
for n,V0 in D.items():
 print(n,flush=True)
 V={k:K.from_dict(F)for k,(e,F)in V0.items()}
 H=V['H19']
 for var in (2,3):
  for m in ('H18r','H15r'):
   T=V[m];A,B=cf(H,var),cf(T,var);Z=A.gcd(B)
   E=(A//Z)*T-(B//Z)*H
   if not E:continue
   mov,E=strip(E)
   v0=E(*p);a,b=[E.derivative(i)(*p)for i in (0,1)]
   print(var,m,'new degrees',E.degrees(),'removed powers',mov,'value zero',not v0,'dB,dU nonzero',[bool(a),bool(b)],flush=True)
   if not v0 and b:out[n]=(m,var,mov,E.to_dict())
dump(out,open('/tmp/mf25-tropical-br-ratio2-q-pole-rank.pkl','wb'))
