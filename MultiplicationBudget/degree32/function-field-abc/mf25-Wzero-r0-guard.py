from flint import fmpq_mpoly_ctx,fmpq,ctx
from pickle import load
ctx.threads=1
for m in ('k','h'):
 n,_,G,V=load(open(f'/tmp/mf25-resonance-active-Wzero-project-{m}.pkl','rb'))
 _,_,U,D,H=load(open(f'/tmp/mf25-resonance-active-Wzero-{m}.pkl','rb'))
 K=fmpq_mpoly_ctx.get(n)
 def cv(Y):return K.from_dict(Y)
 for b in [fmpq(-1,3),fmpq(-1,2)]:
  z={'b':b,'r':0}
  def ev(x):return cv(x).subs(z)
  print(m,b,'original odd, low',ev(U).degrees(),ev(D).degrees(),flush=True)
  print('guard, projected',ev(G).degrees(),[(n,ev(x).degrees()) for n,x in V.items()],flush=True)
  print('freeze coefficient',K.from_dict({i[:-1]+(0,):v for i,v in ev(V['freeze']).to_dict().items() if i[-1]}).degrees(),flush=True)

  F=ev(V[19]).gcd(ev(V[18])).gcd(ev(V[15]))
  P0=ev(G)
  if P0:
   while F and (a:=F.gcd(P0)).total_degree()>0:F=F//a
   print('ordinary r-only residual curve factors',[(v.degrees(),e) for v,e in F.factor()[1]],flush=True)
