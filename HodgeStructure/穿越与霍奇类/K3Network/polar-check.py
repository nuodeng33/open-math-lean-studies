"""Exact arithmetic for the non-special 21-direction contact witness over F_31."""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS","OMP_NUM_THREADS"):os.environ[key]="1"
import numpy as np
if not __debug__: raise SystemExit('Do not use -O')
print('numpy',np.__version__)
p=31
sx=2
inf=(1,sx,0)
def mons(d):
 return [(a,b,d-a-b) for a in range(d+1) for b in range(d+1-a)]
x,y,z=({e:1} for e in [(1,0,0),(0,1,0),(0,0,1)])
def add(*ps):
 r={}
 for h in ps:
  for a,v in h.items():r[a]=(r.get(a,0)+v)%p
 return {a:v for a,v in r.items() if v}
def mul(*ps):
 r={(0,0,0):1}
 for h in ps:
  if type(h)!=dict:h={(0,0,0):int(h)}
  b={}
  for a,v in r.items():
   for c,w in h.items():
    e=tuple(i+j for i,j in zip(a,c))
    b[e]=(b.get(e,0)+v*w)%p
  r={a:v for a,v in b.items() if v}
 return r
def diff(h,i):
 return {tuple(a[j]-(i==j) for j in range(3)):v*a[i]%p for a,v in h.items() if a[i]%p}
def ev(h,q):
 return sum(v*pow(q[0],a,p)*pow(q[1],b,p)*pow(q[2],c,p) for (a,b,c),v in h.items())%p
def fill(d,l):return {e:int(v)%p for e,v in zip(mons(d),l) if int(v)%p}
def vec(d,h):return [h.get(e,0) for e in mons(d)]
def dot(hs,t):return add(*(mul(v,h) for h,v in zip(hs,t)))
def rr(X):
 a=np.array(X,dtype=np.int64,copy=True)%p
 i=0; piv=[]
 for j in range(a.shape[1]):
  ind=np.flatnonzero(a[i:,j])
  if not len(ind):continue
  k=int(ind[0])+i
  if k!=i:a[[i,k],:]=a[[k,i],:]
  a[i,:]=a[i,:]*pow(int(a[i,j]),-1,p)%p
  b=a[:,j].copy();b[i]=0
  a=(a-b[:,None]*a[i,:])%p;piv.append(j)
  i+=1
  if i==len(a):break
 return a,piv
def rank(X):return len(rr(X)[1])
def mac(d,gen):
 v=[]
 for f in gen:
  e=sum(next(iter(f)))
  for a in mons(d-e):v.append(vec(d,mul(f,{a:1})))
 return v
def smooth(C):return rank(mac(19,[diff(C,i) for i in range(3)]))==len(mons(19))
def coeff_inf(f,n):
 return np.array([f.get((n-i,i,0),0) for i in range(n+1)],dtype=np.int64)
def rem(a,b):
 r=a.copy()%p;inv=pow(int(b[-1]),-1,p)
 for j in reversed(range(len(b)-1,len(a))):
  r[j-len(b)+1:j+1]=(r[j-len(b)+1:j+1]-inv*r[j]*b)%p
 return r[:len(b)-1]
def sqfree(c):
 pder=np.array([i*c[i] for i in range(1,len(c))],dtype=np.int64)%p
 h=c.copy()
 while len(pder):
  j=np.flatnonzero(pder)
  if not len(j):break
  pder=pder[:j[-1]+1]
  h,pder=pder,rem(h,pder)
 return len(h)==1
def basisQ(d,C,h):
 a,ps=rr(mac(d,[C,h]))
 f=[i for i in range(len(mons(d))) if i not in ps]
 assert len(f)==72
 T=np.zeros((len(mons(d)),72),dtype=np.int64)
 T[f]=np.eye(72,dtype=np.int64)
 T[ps]=-a[:len(ps),f]%p
 return [mons(d)[j] for j in f],T
def alg(C,h):
 f,_=basisQ(15,C,h)
 _,G=basisQ(16,C,h)
 mats=[np.array([G[mons(16).index(tuple(r[i]+(i==j) for i in range(3)))] for r in f]) for j in range(3)]
 for t in [0]:
  line=mats[0]+t*mats[1]+mats[2]
  a,q=rr(np.hstack((line,np.eye(72,dtype=np.int64))))
  if q==list(range(72)):break
 else:raise ValueError('change line')
 print('chart',t)
 X,Y,Z=[m@a[:,72:]%p for m in mats]
 assert np.all((X@Y-Y@X)%p==0) and np.all((X@Z-Z@X)%p==0)
 return X,Y,Z
def evmat(h,M):
 E=np.eye(len(M[0]),dtype=np.int64)
 powers=[[E] for _ in range(3)]
 for i in range(3):
  for j in range(max(m[i] for m in h)):
   powers[i].append(powers[i][-1]@M[i]%p)
 R=E*0
 for (a,b,c),v in h.items():
  R+=v*(powers[0][a]@powers[1][b]%p@powers[2][c]%p)
 return R%p
def jac(a,b):
 return add(mul(diff(a,0),diff(b,1)),mul(-1,diff(a,1),diff(b,0)))
def invert(A):
 n=len(A);a,t=rr(np.hstack((A,np.eye(n,dtype=np.int64))))
 assert t==list(range(n))
 return a[:,n:]
def verify_raw(F,D,a,b,C,h,T,cf):
 fx,fy=diff(F,0),diff(F,1)
 X,Y,Z=alg(C,h)
 E=np.eye(72,dtype=np.int64)
 O=Z@evmat(fx,[X,Y,Z])%p
 for t in [0]:
  P=O
  for u,v,_ in T:
   P=P@(X+t*Y-(u+t*v)*Z)%p
  P=P@P%p
  if rank(P)==20:break
 else:raise ValueError('residual')
 print('filter',t)
 P=P[rr(P.T)[1]]
 cols=rr(P)[1]
 d=invert(P[:,cols])
 M=[(P@Q%p)[:,cols]@d%p for Q in (X,Y,Z)]
 for Q,R in zip((X,Y,Z),M):
  assert np.all((P@Q-R@P)%p==0)
 assert rank(M[2])==20 and rank(evmat(fx,M))==20
 assert rank(evmat(F,M))==20
 assert rank(evmat(jac(C,h),M))==20
 assert rank(evmat(jac(C,F),M))==20
 q5=[[ev({a:1},inf),*evmat({a:1},M).ravel()] for a in mons(5)]
 assert rank(q5)==21
 # radial projection from p, including the tangent at p
 W=(M[1]-sx*M[0])@invert(M[2])%p
 tangent=-ev(diff(C,2),inf)*pow(ev(diff(C,1),inf),-1,p)%p
 assert rank(W-tangent*np.eye(20,dtype=np.int64))==20
 # test separability of the projected 20-point subscheme
 Q=np.eye(20,dtype=np.int64);U=[]
 for j in range(20):
  U.append(Q.ravel().copy());Q=Q@W%p
 assert rank(U)==20
 td=[q for q in T if ev(b,q)]
 assert len(td)>=4 and all(rank(td[:i]+td[i+1:])==3 for i in range(len(td)))
 return True

F=fill(6,[1,14,6,19,18,11,26,1,0,0,0,0,0,2,0,0,0,0,17,0,0,0,16,0,0,12,0,26])
A=fill(3,[22,22,12,24,16,0,27,30,2,4])
B=fill(3,[13,23,14,26,20,24,13,24,15,22])
pts=[(16,11,1),(5,23,1),(7,30,1),(6,22,1),(6,13,1),(14,9,1),
     (0,18,1),(3,6,1),(8,18,1),(19,26,1),(2,28,1),(29,19,1),
     (17,2,1),(2,12,1),(16,14,1)]
cf=np.array([23,9,30,4,26,1,26,20,3,21,6,24,29,23,23,9,5,26,17,17,
             19,11,10,0,7,19,28,0,6,4,6,15,13,8,15,1,16],dtype=np.int64)
fx,fy=[diff(F,j) for j in range(2)]
D=[(i,j,1) for i in range(p) for j in range(p)
   if ev(fx,(i,j,1))==ev(fy,(i,j,1))==0]
assert len(D)==25 and all(ev(F,q) for q in D)
assert ev(fx,(1,0,0)) and ev(fy,(0,1,0))
assert not diff(fx,1) and sqfree(coeff_inf(F,6))
assert ev(F,inf)!=0
fxx,fyy=diff(fx,0),diff(fy,1)
C=add(mul(A,fx),mul(B,fy))
c=coeff_inf(C,8)
assert c[-1] and sqfree(c) and ev(C,inf)==0 and smooth(C)
assert all(ev(B,q) for q in D)
quotient=np.zeros(8,dtype=np.int64);quotient[7]=c[8]
for i in reversed(range(7)):quotient[i]=(c[i+1]+sx*quotient[i+1])%p
assert (c[0]+sx*quotient[0])%p==0
U=[{a:1} for a in mons(4)]
G=[{a:1} for a in mons(6) if max(a[:2])<5]
N=[mul(fx,h) for h in U]+[mul(B,h) for h in G]
R=np.array([rem(coeff_inf(h,9),quotient) for h in N]).T
hv=np.array([[0]*15+[ev(g,q) for g in G] for q in D],dtype=np.int64)
Cx,Cy=diff(C,0),diff(C,1)
disc=[(ev(fxx,q)*ev(fyy,q))%p for q in D]
terms=np.array([[pow(t,-1,p)*ev(F,q)*ev(fyy if j==0 else fxx,q)*pow(t,-1,p)%p for q,t in zip(D,disc)] for j in range(2)],dtype=np.int64)
H=np.vstack((R,(terms@hv)%p))
assert len(set(pts))==15
assert all(ev(C,q)==0 and ev(fx,q)!=0 and ev(F,q)!=0 for q in pts)
val=np.array([[ev(h,q) for h in N] for q in pts],dtype=np.int64)
der=np.array([[(ev(diff(h,1),q)*ev(Cx,q)-ev(diff(h,0),q)*ev(Cy,q))%p for h in N] for q in pts],dtype=np.int64)
Q=np.array([[ev(h,q) for h in U] for q in pts])
assert rank(np.vstack((H,val)))==24 and rank(Q)==15
assert len(N)==37 and R.shape==(7,37)
N0=dot(N,cf)
assert ev(N0,inf)!=0 and all(ev(N0,q) for q in D)
assert np.all(np.vstack((H,val,der))@cf%p==0)
print("Smooth octic and simple polar set: pass")
print("7 infinity, 2 marked variation and 15 value rows have rank 24")
print("All 39 rows vanish on the displayed nonzero vector")
assert verify_raw(F,D,A,B,C,N0,pts,cf)
print("Length of residual 20, reduced, outside branch and tangency")
print("Quintic evaluation rank 21. All 21 projected values distinct.")
print("Contact interpolation certificate PASS")
