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
out={}
for mode in ('tfast','qintegral'):
 F={n:K.from_dict(P)for n,P in O[mode].items()}
 A,B=c(F[17],'J0',1),c(F[17],'J0',0)
 assert A and not A.degrees()[ns.index('s')]
 G1=A*subst(GG,'J0',A,B)
 P={n:sat(subst(V,'J0',A,B),G1)for n,V in F.items()if n!=17}
 L,M=c(P[18],'s',1),c(P[18],'s',0)
 print(mode,'s pivot',L.degrees()if L else None,'intercept',M.degrees()if M else None,flush=True)
 G2=L*subst(G1,'s',L,M)
 Q={n:sat(subst(V,'s',L,M),G2)for n,V in P.items()if n!=18}
 if mode=='qintegral':
  Q[19]=sat(Q[19].resultant(Q[23],'q'),G2);del Q[23]
 H=Q[15].gcd(Q[19])
 if 23 in Q:H=H.gcd(Q[23])
 assert H and H.total_degree()==0
 assert all(not Q[n] or not any(Q[n].degrees()[2:]) for n in Q if n!='freeze0')
 print(mode,'plane gcd',[(p.degrees(),m)for p,m in H.factor()[1]]if H else 'zero',flush=True)
 out[mode]=(A.to_dict(),B.to_dict(),L.to_dict(),M.to_dict(),G2.to_dict(),{n:V.to_dict()for n,V in Q.items()})
dump((ns,out),open('/tmp/mf25-beta3-first-unbounded-tfast-pivots.pkl','wb'))
