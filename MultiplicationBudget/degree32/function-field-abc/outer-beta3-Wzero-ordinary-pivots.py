from flint import fmpq_mpoly_ctx,ctx
from pickle import load
from functools import reduce
from sys import argv
ctx.threads=1
for free in argv[1:] or ['k','h']:
 ns,W,U,D,Qs=load(open('/tmp/mf25-outer-Wzero-exact-high-'+free+'.pkl','rb'))
 K=fmpq_mpoly_ctx.get(ns); W=K.from_dict(W);G=K.from_dict(U)*K.from_dict(D);t=K.gens()[5];P={n:K.from_dict(x) for n,x in Qs.items()}
 def c(F,n,i):
  j=ns.index(n);return K.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in F.to_dict().items()if e[j]==i})
 def sat(F,G):
  while F and (d:=F.gcd(G)).total_degree()>0:F=F//d
  return F
 def sub(F,n,L,M):
  if not F:return F
  d=F.degrees()[ns.index(n)]
  return sum((c(F,n,i)*M**i*L**(d-i) for i in range(d+1)),K.constant(0))
 for mode in ['qfast','tfast','qintegral','critical']:
  F={n:c(P[n],'q',1) if mode!='qintegral' else P[n] for n in (19,23)}
  for n in (17,18,15):
   C=c(c(P[n],'t',0),'q',3); A=c(P[n],'t',1)
   F[n]=C if mode=='qfast' else (A if mode!='critical' else C+t*A)
  F['freeze']=P['freeze']
  pivot='t' if mode=='critical' else 'g'
  L,M=c(F[17],pivot,1),c(F[17],pivot,0)
  assert L and F[17].degrees()[ns.index(pivot)]==1
  G1=L*sub(G,pivot,L,-M); T={n:sat(sub(V,pivot,L,-M),G1) for n,V in F.items() if n!=17}
  L,M=c(T[18],'s',1),c(T[18],'s',0)
  assert L and T[18].degrees()[3]==1
  G2=L*M*sub(G1,'s',L,-M)
  assert G2
  Q={n:sat(sub(V,'s',L,-M),G2) for n,V in T.items() if n!=18}
  if mode=='qintegral': Q[19]=sat(Q[19].resultant(Q[23],'q'),G2);del Q[23]
  if mode=='critical':
   qs=[Q[19].resultant(Q[i],'g') for i in (23,15) if Q[i]]
  else: qs=[Q[n] for n in Q if n!='freeze']
  if mode=='critical':
   aa=[c(Q[n],'g',j) for n in (19,23,15) for j in range(Q[n].degrees()[2]+1)]
   out=reduce(lambda a,b:a.gcd(b),[W.resultant(x,'b') for x in aa if x])
   assert out and out.total_degree()==0
   print(free,'critical free-g r-support',[(x.degrees(),m) for x,m in out.factor()[1]],flush=True)
  h=reduce(lambda a,b:a.gcd(b),[W]+qs)
  assert h and h.total_degree()==0
  assert Q['freeze'].degrees()[ns.index('tau')]==1 and sat(c(Q['freeze'],'tau',1),G2).total_degree()==0
  assert all(all(e<=0 for e in Val.degrees()[3:]) for n,Val in Q.items() if n!='freeze')
  print(free,mode,'projected W gcd',h.degrees() if h else None,'rows',[(n,Q[n].degrees()) for n in Q],flush=True)
