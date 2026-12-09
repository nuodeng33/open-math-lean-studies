"""Check the surviving odd r103 and r61 supports by exact source guards."""
from pickle import load
from flint import fmpq_poly,ctx
ctx.threads=1
f,Z=load(open('/tmp/mf25-resonance-affine-freeze-both-coeff-r103-q19-J.pkl','rb'))
R=fmpq_poly(f); T=list(map(fmpq_poly,Z['freeze'])); G=list(map(fmpq_poly,Z['G']))
assert len(T)==3 and T[-1]
def prem(A,B):
 A=A[:]
 while len(A)>=len(B):
  j=len(A)-len(B); a=A[-1]; d=B[-1]
  A=[(d*v)%R for v in A]
  for k,v in enumerate(B):A[j+k]=(A[j+k]-a*v)%R
  while A and not A[-1]:A.pop()
 return A
g=prem(G,T)
print('r103 exact reduced G modulo frozen quadratic, degree',len(g)-1,flush=True)
assert not g
f,H,_,_,_=next(t for t in load(open('/tmp/mf25-resonance-affine-q19-off-curve-odd-fibers-1-3-19-55-61-103.pkl','rb')) if len(t[0])==62)
f0,H0,_,_,_=load(open('/tmp/mf25-resonance-affine-q23-degree61-61.pkl','rb'))[0]
R=fmpq_poly(f)
assert fmpq_poly(f0)%R==0
b0=-fmpq_poly(H0[0]); a,b,c=map(fmpq_poly,H)
print('r61 from q23 and q19 has the same exact r factor',flush=True)
assert c==1
assert not ((b0*b0+b*b0+a)%R)
b1=(-b-b0)%R
print('r61 explicitly splits as two b roots; distinct',b0!=b1,flush=True)
names,W,D,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,_,_,_,m0,m1,_,_=load(open('/tmp/mf25-resonance-affine-J-pivot-loss.pkl','rb'))
from flint import fmpq_mpoly_ctx
K=fmpq_mpoly_ctx.get(('b','r','J0'))
def br(x):return K.from_dict({e[:3]:v for e,v in x.items()})
C=br(m0).gcd(br(m1))
def specialize(P,bv):
 D={}
 for e,a in P.to_dict().items():D.setdefault(e[2],{}).setdefault(e[0],{})[e[1]]=a
 out=[]
 for j,row in D.items():
  A=[]
  for i in range(max(row)+1):
   d=row.get(i,{})
   A.append(fmpq_poly([d.get(k,0) for k in range(max(d,default=0)+1)])%R)
  q=fmpq_poly()
  for z in reversed(A):q=(q*bv+z)%R
  if q:out.append(j)
 return out
for i,bv in enumerate((b0,b1)):
 flags=[not specialize(x,bv) for x in (br(W),C,br(D))]
 print('r61 b root',i,'exact zero W,C,D',flags,flush=True)
 assert any(flags)
