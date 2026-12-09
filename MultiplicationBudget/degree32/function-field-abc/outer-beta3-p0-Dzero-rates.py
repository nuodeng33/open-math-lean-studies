from pickle import load
from functools import reduce
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,G,X=load(open('/tmp/mf25-outer-p0-Dzero-first-high-a.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);G=K.from_dict(G);P={n:K.from_dict(x) for n,x in X.items()}; t=K.gens()[ns.index('t')]
def c(F,n,i):
 j=ns.index(n);return K.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in F.to_dict().items()if e[j]==i})
def sat(F,G):
 while F and (d:=F.gcd(G)).total_degree()>0:F=F//d
 return F
def sub(F,n,L,M):
 if not F:return F
 d=F.degrees()[ns.index(n)]
 return sum((c(F,n,i)*M**i*L**(d-i) for i in range(d+1)),K.constant(0))
for mode in ('qfast','tfast','qintegral','critical'):
 F={n:c(P[n],'q',1) if mode!='qintegral' else P[n] for n in (19,23)}
 for n in (17,18,15):
  C=c(c(P[n],'t',0),'q',3); A=c(P[n],'t',1)
  F[n]=C if mode=='qfast' else (A if mode!='critical' else C+t*A)
 F['freeze']=P['freeze']
 G1=G
 if mode=='critical':
  U,V=c(F[17],'t',1),c(F[17],'t',0)
  assert U and U.gcd(V).total_degree()==0
  print('t loss impossible',flush=True)
  L,M=c(F[17],'t',1),c(F[17],'t',0)
  G1=L*sub(G,'t',L,-M); F={n:sat(sub(V,'t',L,-M),G1) for n,V in F.items() if n!=17}
 g1,g0=c(F[18],'g',1),c(F[18],'g',0)
 gl=g1.gcd(g0)
 if 17 in F:gl=gl.gcd(F[17])
 assert gl and gl.total_degree()==0
 print(mode,'g loss impossible',flush=True)
 assert g1 and F[18].degrees()[-1]==1
 G2=g1*sub(G1,'g',g1,-g0)
 Q={n:sat(sub(V,'g',g1,-g0),G2) for n,V in F.items() if n!=18}
 if mode=='qintegral':
  Q[19]=sat(Q[19].resultant(Q[23],'q'),G2); del Q[23]
 h=reduce(lambda a,b:a.gcd(b),(X for n,X in Q.items() if n!='freeze'))
 assert h and h.total_degree()==0
 assert all(all(i<=0 for i in V.degrees()[1:]) for n,V in Q.items() if n!='freeze')
 assert Q['freeze'].degrees()[ns.index('tau')]==1 and sat(c(Q['freeze'],'tau',1),G2).total_degree()==0
 print(mode,'projected degrees',[(n,p.degrees()) for n,p in Q.items()],'curve gcd',[(f.degrees(),m) for f,m in h.factor()[1]] if h else None,flush=True)
