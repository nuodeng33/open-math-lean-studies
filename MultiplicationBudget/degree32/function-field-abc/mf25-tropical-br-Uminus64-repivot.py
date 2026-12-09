from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
D=load(open('/tmp/mf25-tropical-br-Uminus64-groups.pkl','rb'))
K=fmpq_mpoly_ctx.get(('U','V','u','v'));U,V,u,v=K.gens()
p=(fmpq(-64,27),fmpq(-2,3),0,0)
def c(F,j):return K.from_dict({e:w for e,w in F.to_dict().items()if e[j]==0})
def mt(F):
 D=F.to_dict();a=min(e[2]for e in D);b=min(e[3]for e in D)
 return (a,b),K.from_dict({(i,j,k-a,l-b):v for(i,j,k,l),v in D.items()})
O={}
for n,V in D.items():
 P={k:K.from_dict(F)for k,(e,F)in V.items()};S,T=P['s0'],P['guard']
 print(n,flush=True);C={}
 def ev(F):
  if n not in ('zero','neg-third'):return K.constant(F(*p))
  D={}
  for (i,j,k,l),w in F.to_dict().items():
   if k==0:D[0,0,0,l]=D.get((0,0,0,l),0)+w*p[0]**i*p[1]**j
  return K.from_dict(D)
 def fac(F):return [(str(x),m)for x,m in F.factor()[1]]if F else 'zero'
 for j in (2,3):
  A,B=c(S,j),c(T,j);d=A.gcd(B);L,M=B//d,A//d
  E=L*S-M*T
  if not E:continue
  xy,E=mt(E)
  for k,U in [('s0',S),('guard',T)]:
   a,b=[ev(U.derivative(i))for i in (0,1)];c0,d0=[ev(E.derivative(i))for i in (0,1)]
   det=a*d0-b*c0
   print('axis',j,'strip',xy,k,'value',fac(ev(E)),'pivot multiplier',fac(ev(M if k=='s0'else L)),'det',fac(det),flush=True)
   if det and not ev(E):C[j,k]=(E.to_dict(),det.to_dict(),ev(M if k=='s0'else L).to_dict())
 O[n]=C
dump(O,open('/tmp/mf25-tropical-br-Uminus64-repivot.pkl','wb'))
