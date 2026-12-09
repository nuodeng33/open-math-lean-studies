from pickle import load,dump
from flint import fmpq_mpoly_ctx,fmpq_poly,ctx
ctx.threads=1
ns,lo,hi,R=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
names=('b','r','q','t'); K=fmpq_mpoly_ctx.get(names);b,r,q,t=K.gens();one=K.constant(1);zero=K.constant(0)
def rd(D):
 for e,c in D.items():
  v=dict(zip(ns,e))
  if any(v[k] for k in ('A','U','nu')):continue
  yield v,K.from_dict({tuple(v.get(k,0) for k in names):c})
def odd(D):
 R=[zero,zero,zero]
 for v,c in rd(D):
  assert not any(v[n] for n in ('a','l','i','u','v','F'))
  j=0 if v['h'] else 1 if v['k'] else 2
  R[j]+=c
 return R
a,b0,c=odd(lo[9]);d,e,f=odd(lo[5]);W=a*e-b0*d
N={'h':b0*f-e*c,'k':d*c-a*f}
nn=('a','l','i','u','v')
def low(D):
 L=list(rd(D));m=max(v['h']+v['k'] for v,c in L);T=[zero]*6
 for v,c in L:
  idx=[i for i,n in enumerate(nn) if v[n]]
  assert len(idx)<=1
  T[idx[0] if idx else 5]+=c*N['h']**v['h']*N['k']**v['k']*W**(m-v['h']-v['k'])
 return T
def sat(F,G):
 while F and (d:=F.gcd(G)).total_degree()>0:F=F//d
 return F
def det(X):
 X=[z.copy() for z in X];d=one;sgn=1
 for j in range(len(X)-1):
  rr=next((k for k in range(j,len(X)) if X[k][j]),None)
  if rr is None:return zero
  if rr!=j:X[rr],X[j]=X[j],X[rr];sgn=-sgn
  a=X[j][j]
  for i in range(j+1,len(X)):
   for k in range(j+1,len(X)):
    num=a*X[i][k]-X[i][j]*X[j][k]
    X[i][k],rem=divmod(num,d);assert not rem
   X[i][j]=zero
  d=a
 return sgn*X[-1][-1]
rows=[low(D) for D in [lo[6],lo[11],lo[7],lo[3],lo['prefix'],R]]
Z=sat(det(rows),W)
print('low augmented factors',[(p.degrees(),m,len(p.to_dict())) for p,m in Z.factor()[1]],flush=True)
assert [(p.degrees()[:2],m) for p,m in Z.factor()[1]]==[((7,15),1)]
ti=ns.index('t');Jn=hi[15].copy()
for ex,c in hi[23].items():
 v=ex[:ti]+(ex[ti]+1,)+ex[ti+1:];Jn[v]=Jn.get(v,0)+c
hi[15]={v:c for v,c in Jn.items() if c}
def assert_only_odd_cubic(R):
 assert R
 for p,m in R.factor()[1]:
  if p.degrees()[1]%2:assert p.total_degree()==3 and (3*r**3-6*r**2+9*r-4)%p==0

def coef(X,k,i):
 j=names.index(k);return K.from_dict({e[:j]+(0,)+e[j+1:]:c for e,c in X.to_dict().items() if e[j]==i})
def rf(F):return [(int(p.degrees()[1]),m) for p,m in F.factor()[1]] if F else None
from functools import reduce
def odd_cubic(rows,guard):
 R=fmpq_poly([-4,9,-6,3])
 def trim(a):
  while a and not a[-1]:a.pop()
  return a
 def cv(F):
  if not F:return []
  a=[fmpq_poly() for i in range(int(F.degrees()[0])+1)]
  for e,c in F.to_dict().items():
   assert not any(e[2:]);i,j=map(int,e[:2]);a[i][j]=c
  return trim([x%R for x in a])
 def inv(a):
  d,x,_=a.xgcd(R);assert d.degree()==0;return (x/d[0])%R
 def rem(a,b):
  q=inv(b[-1]);a=a[:]
  while len(a)>=len(b) and a:
   k=len(a)-len(b);u=a[-1]*q%R
   for j,x in enumerate(b):a[j+k]=(a[j+k]-u*x)%R
   trim(a)
  return a
 def gcd(a,b):
  while b:a,b=b,rem(a,b)
  if a:return [x*inv(a[-1])%R for x in a]
  return []
 b=reduce(gcd,[cv(X) for X in rows])
 return b,rem(cv(guard),b) if b else None
picked=None
for dropped in (2,3):
 T=[r for i,r in enumerate(rows) if i!=dropped]
 H=[r[:5] for r in T];D=det(H)
 if not D:continue
 U={n:det([row[:j]+[-v[5]]+row[j+1:] for row,v in zip(H,T)]) for j,n in enumerate(nn)}
 g=W*D
 print('drop',dropped,'minor not a unit along low factors',[(p.degrees(),bool(D%p==0)) for p,m in Z.factor()[1]],flush=True)
 picked=D if dropped==2 else picked
 out={}
 O={n:x*D for n,x in N.items()};O.update({n:x*W for n,x in U.items()})
 for n,F in hi.items():
  L=list(rd(F));md=max(sum(v[k] for k in O)for v,c in L)
  H=zero
  for v,c in L:
   z=c*g**(md-sum(v[k] for k in O))
   for k,a in O.items():
    if v[k]:z*=a**v[k]
   H+=z
  out[n]=sat(H,g)
 for mode in ('qfast','tfast','qintegral','critical'):
  K0={n:coef(out[n],'q',1) if mode!='qintegral' else out[n] for n in (19,23)}
  if mode=='qintegral':
   K0[19]=sat(K0[19].resultant(K0[23],'q'),g);del K0[23]
  for n in (17,18,15):
   C=coef(coef(out[n],'t',0),'q',3);A=coef(out[n],'t',1)
   K0[n]=C if mode=='qfast' else (A if mode!='critical' else C+t*A)
  if mode=='critical':
   def cross(A,B):return coef(A,'t',1)*coef(B,'t',0)-coef(B,'t',1)*coef(A,'t',0)
   K0={**{k:V for k,V in K0.items() if k in (19,23)},**{i:cross(K0[17],K0[i]) for i in (18,15)}}
  F=[sat(V,g) for V in K0.values() if V]
  h=reduce(lambda a,b:a.gcd(b),[Z.resultant(V,'b') for V in F])
  assert_only_odd_cubic(h)
  C=odd_cubic([Z]+F,g)
  assert C[0] and C[1]==[]
  print(dropped,mode,'r support',rf(h),'odd cubic b degree',len(C[0])-1,'guard zero',flush=True)
assert picked
res=Z.resultant(sat(picked,W),'b')
assert_only_odd_cubic(res)
C=odd_cubic([Z,picked],W)
assert C[0] and C[1]==[]
print('missing row-7 reconstruction minor, r support',rf(res),'odd cubic guard zero',flush=True)
