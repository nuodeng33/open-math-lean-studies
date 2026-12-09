from pickle import load
from flint import fmpq_mpoly_ctx,fmpq,ctx
ctx.threads=1
ns,D=load(open('/tmp/mf25-generic-lost-s23-scout.pkl','rb'))
_,O=load(open('/tmp/mf25-generic-lost-s23-odd-constantJ.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);g=K.gens();u=fmpq(1,3)
def ev(F):return K.from_dict(F).compose(K.constant(u),K.constant(u),*g[2:])
for n,(Y,P,Dets,G) in D.items():
 Y=ev(Y);QQ=[ev(F)for F in O[n][2]]
 Q=Y
 for F in QQ:Q=Q.gcd(F)
 print(n,'joint J gcd at b=r=1/3',Q,'guard zero',not(ev(G)%Q)if Q else None,flush=True)
