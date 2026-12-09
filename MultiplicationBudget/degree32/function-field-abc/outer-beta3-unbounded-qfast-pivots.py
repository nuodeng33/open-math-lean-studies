from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,G,O=load(open('/tmp/mf25-beta3-first-unbounded-normal-scout.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);GG=K.from_dict(G)
def c(F,n,i):
 j=ns.index(n)
 return K.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in F.to_dict().items()if e[j]==i})
def sat(F,G):
 while F and (d:=F.gcd(G)).total_degree()>0:F=F//d
 return F
def subst(F,n,L,M):
 d=F.degrees()[ns.index(n)]
 return sum((c(F,n,i)*(-M)**i*L**(d-i)for i in range(d+1)),K.constant(0))

R={}
for mode in ('qfast','critical'):
 F={n:K.from_dict(P)for n,P in O[mode].items()}
 v='J0' if mode=='qfast' else 't'
 A,B=c(F[17],v,1),c(F[17],v,0)
 G1=A*subst(GG,v,A,B)
 P={n:sat(subst(V,v,A,B),G1)for n,V in F.items()if n!=17}
 L,M=c(P[23],'s',1),c(P[23],'s',0)
 G2=L*subst(G1,'s',L,M)
 Q={n:sat(subst(V,'s',L,M),G2)for n,V in P.items()if n!=23}
 print(mode,[(n,F.degrees(),len(F.to_dict()))for n,F in Q.items()],flush=True)
 if mode=='qfast':
  H=Q[19].gcd(Q[18]).gcd(Q[15]);assert H and H.total_degree()==0
  assert not Q['freeze0']
  print('plane gcd',H.degrees(),flush=True)
 else:
  A0=Q[19].resultant(Q[18],'J0');B0=Q[19].resultant(Q[15],'J0');H=A0.gcd(B0)
  print('plane resultant degrees',[V.degrees()for V in (A0,B0,H)],flush=True)
 R[mode]=(G2.to_dict(),{n:F.to_dict()for n,F in Q.items()})
dump((ns,R),open('/tmp/mf25-beta3-first-unbounded-qfast-pivots.pkl','wb'))
