"""Certify the unique candidate lies in D=0 using modular rank + exact vanishing."""
from flint import ctx,fmpq_poly
from pickle import load,dump
from sys import argv
ctx.threads=1
free=argv[1]
spec=[tuple(map(int,x.split(':'))) for x in argv[2:]]
ns,_,_,V=load(open(f'/tmp/mf25-Wzero-vertical-qfree-{free}.pkl','rb'))
_,_,_,D,_=load(open(f'/tmp/mf25-resonance-active-Wzero-{free}.pkl','rb'))
_,_,_,Y=load(open(f'/tmp/mf25-resonance-active-Wzero-project-{free}.pkl','rb'))
Z=load(open(f'/tmp/mf25-Wzero-vertical-z-fibers-{free}.pkl','rb'))
def c(X,j,m):
 return {v[:j]+(0,)+v[j+1:]:a for v,a in X.items() if v[j]==m}
L=[]
for n in (19,18,15):
 for i in range(max(k[4] for k in Y[n])+1):
  x=c(Y[n],4,i)
  if x:L.append(x)
zero=fmpq_poly();zz=fmpq_poly([0,1]);r=(1-zz**2)/3
for degree,side,count in spec:
 fr=fmpq_poly(next(x for rr,fs in Z if len(rr)==degree+1 for j,(x,m) in enumerate(fs) if j==side))
 def inv(pol):
  g,u,_=pol.xgcd(fr);assert g.degree()==0
  return (u/g[0])%fr
 b=(fmpq_poly([-2,4,-26,10,-11,1])*inv(18*fmpq_poly([4,-1,1])))%fr
 def ev(X):
  buckets={}
  for (i,j,g,s,q,t,tau),v in X.items():
   assert not s and not q and not t and not tau
   buckets.setdefault(g,{}).setdefault(i,{})[j]=v
  data={}
  for g,block in buckets.items():
   out=zero
   for i in range(max(block,default=0),-1,-1):
    C=block.get(i,{})
    v=fmpq_poly([C.get(j,0) for j in range(max(C,default=-1)+1)])(r)
    out=(out*b+v)%fr
   if out:data[g]=out
  return data
 a=ev(D)
 assert set(a)=={0,1}
 g=(-a[0]*inv(a[1]))%fr
 print(free,degree,side,'D monic pivot solved',flush=True)
 for i,X in enumerate([V[0][0],*L[:count]]):
  y=ev(X);r0=zero
  for j in range(max(y,default=0),-1,-1):r0=(r0*g+y.get(j,zero))%fr
  assert not r0
  print('exact zero row',i,flush=True)
 dump((list(fr),list(g),count),open(f'/tmp/mf25-Wzero-vertical-good-rank-D-{free}-{degree}-{side}.pkl','wb'))
