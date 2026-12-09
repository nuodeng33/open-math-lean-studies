from flint import fmpq_mpoly_ctx,ctx
from pickle import load
from functools import reduce
from sys import argv
from flint import fmpq_poly
ctx.threads=1
def over_residue(p,rows,G):
 d=int(p.degrees()[1]); R=fmpq_poly([next((v for e,v in p.to_dict().items() if int(e[1])==j),0) for j in range(d+1)])
 def trim(a):
  while a and not a[-1]:a.pop()
  return a
 def cf(F):
  w={}
  for e,a in F.to_dict().items():
   i,j=map(int,e[:2]); key=tuple(e[2:]); z=w.setdefault(key,{})
   t=z.setdefault(i,fmpq_poly());t[j]=a
  return {n:trim([z.get(j,fmpq_poly())%R for j in range(max(z)+1)]) for n,z in w.items()}
 def inv(a):
  d,x,_=a.xgcd(R); assert d.degree()==0
  return (x/d[0])%R
 def rem(a,b):
  q=inv(b[-1]);a=a[:]
  while a and len(a)>=len(b):
   k=len(a)-len(b);z=(a[-1]*q)%R
   for j,x in enumerate(b):a[j+k]=(a[j+k]-z*x)%R
   trim(a)
  return a
 def gcd(a,b):
  while b:a,b=b,rem(a,b)
  if not a:return a
  q=inv(a[-1]);return [(x*q)%R for x in a]
 zeros=(0,)*5
 B=reduce(gcd,[cf(P).get(zeros,[]) for P in rows])
 assert B
 rr=[(n,rem(a,B)) for n,a in cf(G).items() if rem(a,B)]
 assert len(B)>1 and not rr
 return len(B)-1,B,rr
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
  assert L
  C=reduce(lambda a,b:a.gcd(b),[W,L,M]); R=W.resultant(L,'b').gcd(W.resultant(M,'b'))
  assert R and C.total_degree()==0
  assert sorted((int(u.degrees()[1]),m) for u,m in R.factor()[1])==([(3,2),(6,1)] if free=='h' and mode=='qfast' else [])
  if mode=='qfast':
   for f,m in R.factor()[1]:
    if f.degrees()[1]%2: print('first loss odd',free,mode,f,over_residue(f,[W,L,M],G),flush=True)
  print(free,mode,'first loss plane gcd',C.degrees(), 'r support',[(u.degrees()[1],m) for u,m in R.factor()[1]],flush=True)
  G1=L*sub(G,pivot,L,-M);T={n:sat(sub(V,pivot,L,-M),G1) for n,V in F.items() if n!=17}
  L,M=c(T[18],'s',1),c(T[18],'s',0)
  if mode=='critical':
   R1=L.resultant(M,'g')
   assert R1 and W.gcd(R1).total_degree()==0
   print(free,mode,'second loss projected gcd',W.gcd(R1).degrees(),flush=True)
   lg=[c(P,'g',i) for P in [L,M] for i in range(P.degrees()[2]+1)]
   H=reduce(lambda a,b:a.gcd(b),[W.resultant(z,'b') for z in lg if z])
   assert H and sorted((int(u.degrees()[1]),m) for u,m in H.factor()[1])==[(6,1)]
   print('g free',free,[(str(a),m) for a,m in H.factor()[1]],flush=True)
   cs=[c(T[n],'s',i) for n in (19,23,15) for i in (0,1)]
   rows=[W,R1]+[P.resultant(S,'g') for P in (L,M) for S in cs]
   rr=[W.resultant(X,'b') for X in rows[1:] if X]
   H=reduce(lambda a,b:a.gcd(b),rr)
   assert H and sorted((int(u.degrees()[1]),m) for u,m in H.factor()[1])==(([(1,2)] if free=='k' else [])+[(3,4),(6,1),(6,2)])
   print('s free',free,[(str(a) if a.degrees()[1]<8 else a.degrees()[1],m) for a,m in H.factor()[1]],flush=True)
   for pf,m in H.factor()[1]:
    if pf.degrees()[1]%2: print('s-free odd',free,pf,over_residue(pf,rows,G1),flush=True)
  else:
   R=W.resultant(L,'b').gcd(W.resultant(M,'b'))
   if mode=='qintegral':
    T[19]=sat(T[19].resultant(T[23],'q'),G1); del T[23]
   ws=[c(T[n],'s',j) for n in (19,23,15) if n in T for j in range(T[n].degrees()[3]+1)]
   er=reduce(lambda a,b:a.gcd(b),[W.resultant(J,'b') for J in [L,M]+ws if J])
   assert er and er.total_degree()==0 and reduce(lambda a,b:a.gcd(b),[W,L,M]).total_degree()==0
   print(free,mode,'second loss base gcd',reduce(lambda a,b:a.gcd(b),[W,L,M]).degrees(),'s-free support',[(u.degrees()[1],m) for u,m in er.factor()[1]],flush=True)
