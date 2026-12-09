"""Recover exact normal ratios from odd z fibers with a linear q coordinate."""
from pickle import load,dump
from flint import fmpq_poly,ctx
ctx.threads=1
C0,A0,B0,H,Pv,Qv=load(open('/tmp/mf25-resonance-compact-W-jgraph-leading-parity.pkl','rb'))
L=load(open('/tmp/mf25-resonance-compact-W-jgraph-linear-ratio-fibers.pkl','rb'))
def monic(A):
 A=fmpq_poly(A);return A/A[A.degree()]
data=[]; roots=[]
for name,z0,U,V in L:
 if len(z0)>18 or U is None:continue
 R=monic(z0);u,v=map(fmpq_poly,(U,V))
 g,s,_=u.xgcd(R);assert g.degree()==0
 root=(-s*v/g[0])%R
 if not any(r==R and q==root for r,q in roots):
  roots.append((R,root))
  data.append((name,list(R),[list(-root),[1]],None))
for name,z0,U,V in L:
 if len(z0)>18 or U is not None:continue
 R=monic(z0);a,b,c=map(fmpq_poly,V)
 r=next(v for h,v in roots if h==R)
 assert not ((a+b*r+c*r*r)%R)
 g,u,_=c.xgcd(R);assert g.degree()==0
 s=(-b*u/g[0]-r)%R
 if s!=r:data.append((name+' second q root',list(R),[list(-s),[1]],None))
out=[]
def trim(A):
 while A and not A[-1]:A.pop()
 return A
for name,z0,Q,even in data:
 if even or len(Q)<=1:continue
 if len(Q)!=2:
  print('unclassified non-linear q fiber',name,len(z0)-1,len(Q)-1,flush=True);continue
 R=fmpq_poly(z0); q=-fmpq_poly(Q[0])
 def rd(P):
  D={}
  for (i,j,k),a in P.items():D.setdefault(j,{}).setdefault(k,{})[i]=a
  L=[]
  for j in range(max(D)+1):
   xs=D.get(j,{})
   F=[]
   for k in range(max(xs,default=0)+1):
    d=xs.get(k,{})
    F.append(fmpq_poly([d.get(i,0) for i in range(max(d,default=0)+1)])%R)
   u=fmpq_poly()
   for f in reversed(F):u=(u*q+f)%R
   L.append(u)
  return trim(L)
 def mn(A):
  if not A:return A
  d,v,_=A[-1].xgcd(R);assert d.degree()==0; v=v/d[0]
  return [(u*v)%R for u in A]
 def rem(A,B):
  A=A[:]
  while len(A)>=len(B):
   i=len(A)-len(B);a=A.pop()
   for j in range(len(B)-1):A[i+j]=(A[i+j]-a*B[j])%R
   trim(A)
  return A
 def gcd(A,B):
  if len(B)>len(A):A,B=B,A
  while B:
   B=mn(B);A,B=B,rem(A,B)
  return mn(A)
 rows=[rd(P) for P in H.values()]
 G=gcd(gcd(rows[0],rows[1]),rows[2])
 X=[rd(x) for x in (Pv,Qv)]
 flags=[len(gcd(G,f))-1 for f in X]
 print(name,'z degree',len(z0)-1,'effective tangent degrees',[len(u)-1 for u in rows],
    'common tangent degree',len(G)-1,'gcd degrees with leading P,Q',flags,flush=True)
 out.append((name,z0,Q,[list(f) for f in G],flags))
dump(out,open('/tmp/mf25-resonance-compact-W-jgraph-small-odd-normal-all.pkl','wb'))
