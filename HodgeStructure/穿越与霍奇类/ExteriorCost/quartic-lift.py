"""Exact finite-field checks for the extra marked point in a quartic pencil."""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS","OMP_NUM_THREADS"): os.environ[key]="1"
from itertools import combinations
import numpy as np
if not __debug__:raise SystemExit("do not use -O")
p=101
def mons(d):return [(i,j) for i in range(d+1) for j in range(d+1-i)]
def fill(d,A):return {u:int(x)%p for u,x in zip(mons(d),A) if x%p}
def vec(d,H):return [H.get(u,0) for u in mons(d)]

def add(*Hs):
 R={}
 for H in Hs:
  for u,c in H.items():R[u]=(R.get(u,0)+c)%p
 return {u:c for u,c in R.items() if c}
def prod(*Hs):
 R={(0,0):1}
 for h in Hs:
  if type(h)!=dict:h={(0,0):int(h)}
  T={}
  for (i,j),c in R.items():
   for (k,l),d in h.items():T[i+k,j+l]=(T.get((i+k,j+l),0)+c*d)%p
  R={u:c for u,c in T.items() if c}
 return R
def lin(B,t):return add(*(prod(h,k) for h,k in zip(B,t)))

def diff(H,r):
 return {(i-(r==0),j-(r==1)):c*(i if r==0 else j)%p for (i,j),c in H.items() if i and r==0 or j and r==1}
def jac(H,F):return add(prod(diff(H,0),diff(F,1)),prod(-1,diff(H,1),diff(F,0)))
def hp(H,d):return add(prod(d,H),prod(-1,{(1,0):1},diff(H,0)),prod(-1,{(0,1):1},diff(H,1)))
def ev(H,w):
 x,y=w
 return sum(c*pow(x,i,p)*pow(y,j,p) for (i,j),c in H.items())%p
def basis(d):return [{u:1} for u in mons(d)]
def at(B,w):return [ev(h,w) for h in B]
def at_all(B,S):return [at(B,w) for w in S]
def rr(A):
 M=np.array(A,dtype=np.int64)%p
 r=0;piv=[]
 for j in range(M.shape[1]):
  ks=np.flatnonzero(M[r:,j])
  if not len(ks):continue
  i=r+int(ks[0])
  if i!=r:M[[i,r]]=M[[r,i]]
  M[r]=M[r]*pow(int(M[r,j]),-1,p)%p
  t=M[:,j].copy();t[r]=0
  M=(M-t[:,None]*M[r])%p
  piv.append(j);r+=1
  if r==len(M):break
 return M,piv
def rank(A):return len(rr(A)[1])
def ker(A):
 M,col=rr(A)
 return [[int(i==j) if i not in col else int(-M[col.index(i),j]%p) for i in range(M.shape[1])] for j in range(M.shape[1]) if j not in col]
def select(B,A):return [lin(B,u) for u in ker(A)]

def mac(d,ideals):return [vec(d,prod(h,b)) for h,k in ideals for b in basis(d-k)]
def smooth(H,d):
 a=[diff(H,0),diff(H,1),hp(H,d)]
 u=3*(d-2)+1
 return rank(mac(u,[(m,d-1) for m in a]))==len(mons(u))
def roots(H):return [(x,y) for x in range(p) for y in range(p) if not ev(H,(x,y))]
def never(f,S):return all(ev(f,w) for w in S)
def always(f,S):return all(not ev(f,w) for w in S)
def invert(M):
 a,c=rr(np.hstack((M,np.eye(len(M),dtype=np.int64))))
 assert c==list(range(len(M)))
 return a[:,len(M):]
class Fail(Exception):pass
def test(x):
 if not x:raise Fail
W=fill(3,[73, 2, 75, 34, 81, 40, 57, 37, 77, 97])
F=fill(6,[17, 2, 99, 31, 65, 9, 48, 98, 51, 95, 20, 23, 1, 31, 64, 59, 43, 4, 60, 81, 31, 29, 18, 18, 100, 43, 31, 74])
A=fill(3,[22, 47, 61, 44, 14, 49, 92, 84, 22, 69])
B=fill(3,[75, 72, 84, 77, 85, 50, 40, 5, 54, 31])
Z=fill(2,[1, 37, 96, 90, 16, 1])
E=[(87, 79), (26, 30), (94, 24), (3, 76), (41, 49), (84, 73), (98, 83)]
t=(98, 48)
T=[(23, 52), (73, 43), (99, 62), (70, 47), (30, 42), (75, 92), (11, 87), (28, 93), (47, 44)]
K=[(48, 95), (78, 40)]
L=[(10, 66), (46, 64), (54, 59), (55, 1), (62, 9), (91, 6)]


def matrices(d,f,e,g):
 # homogeneous complete intersection, affine chart z=1
 N=d*e;m=d+e-2
 def quo(k):
  M,pv=rr(mac(k,[(f,d),(g,e)]))
  rest=[j for j in range(len(mons(k))) if j not in pv]
  assert len(rest)==N
  U=np.zeros((len(mons(k)),N),dtype=np.int64)
  U[rest]=np.eye(N,dtype=np.int64);U[pv]=-M[:len(pv),rest]%p
  return rest,U
 L,_=quo(m);_,U=quo(m+1)
 X,Y,D=[np.stack([U[mons(m+1).index((mons(m)[k][0]+a,mons(m)[k][1]+b))] for k in L]) for a,b in ((1,0),(0,1),(0,0))]
 N0=invert(D)
 X=X@N0%p;Y=Y@N0%p
 assert not np.any((X@Y-Y@X)%p)
 assert not np.any(evm(f,(X,Y))) and not np.any(evm(g,(X,Y)))
 return X,Y
def evm(f,M):
 X,Y=M;I=np.eye(len(X),dtype=np.int64)
 a,b=[I],[I]
 for j in range(max((k+l for (k,l) in f),default=0)):
  a.append(a[-1]@X%p);b.append(b[-1]@Y%p)
 return sum((c*(a[i]@b[j]) for (i,j),c in f.items()),I*0)%p
def unit(Q,M):
 return rank(evm(Q,M))==len(M[0])
def cut(M,h,n):
 I=evm(h,M);J=I[rr(I.T)[1]]
 assert len(J)==n
 cols=rr(J)[1];d=invert(J[:,cols])
 R=tuple((J@q%p)[:,cols]@d%p for q in M)
 for a,b in zip(R,M):assert not np.any((a@J-J@b)%p)
 return R
def tr(M):return int(np.trace(M))%p

Q,R=diff(F,0),diff(F,1)
C=add(prod(A,Q),prod(B,R))
assert all(smooth(f,d) for f,d in ((W,3),(F,6),(Z,2),(C,8)))
D=matrices(5,Q,5,R)
assert all(unit(f,D) for f in [F,jac(Q,R),W,B,Z])
assert len(E)==7 and len(T)==9 and len(K)==2 and len(L)==6
assert len(set(E+[t]+T+K+L))==25
assert always(A,E+K) and always(B,E+K) and never(jac(A,B),E+K)
assert always(W,E+[t]+T+L) and never(W,K) and always(C,E+[t]+T+L+K)
assert never(jac(C,W),E+T+L)
assert not ev(jac(W,C),t) and ev(jac(W,jac(W,C)),t)
assert always(Z,L) and never(Z,E+[t]+T+K) and never(jac(W,Z),L)
assert never(F,T+K) and never(jac(C,F),T+K)
assert rank(at_all(basis(3),E))==7 and rank(at_all(basis(3),T))==9
assert rank([vec(3,m) for m in [A,B,W]])==3
ZC=matrices(2,Z,8,C)
assert unit(jac(C,Z),ZC)
G=cut(ZC,W,10)
assert all(unit(f,G) for f in [F,jac(F,C),W])
def s_rank(d):
 return rank(np.vstack((np.array(at_all(basis(d),T+K)),np.stack([evm(h,G).ravel() for h in basis(d)]).T)))
assert s_rank(5)==21
print("Smoothness, transverse sets, unique tangency, Γ, quintic evaluation PASS")

# Rank 7 for W and Z, modulo their independent scales.
rows=[[ev(A,t),ev(B,t)]+[0]*6]
for x in L:
 j=ev(jac(C,Z),x);k=ev(jac(C,W),x)
 rows.append([-j*ev(A,x),-j*ev(B,x)]+[k*u for u in at(basis(2),x)])
assert rank(rows)==7
print("Seven moving-curve equations have rank",rank(rows))

# Rank 21 after forgetting all points except the marked output.
S=[prod(u,h) for u in [Q,R] for h in basis(3)]+[prod(hp(F,6),h) for h in [A,B]]
assert rank([vec(8,f) for f in S])==22
assert rank(np.vstack((np.array(at_all(S,T+K+L)),np.stack([evm(h,G).ravel() for h in S]).T)))==21
print("Restricted marked differential has rank 21")

# Read the net of skew matrices on the five quartics.
J=evm(jac(Q,R),D)
Dbase=evm(prod(Z,F),D)@invert(evm(W,D))%p@invert(J)%p@invert(J)%p
X1=evm(diff(R,1),D);X2=evm(diff(Q,0),D);X3=(-evm(diff(Q,1),D))%p
def lam(u,v):
 plus=evm(add(prod(u,diff(v,0)),prod(-1,v,diff(u,0))),D)
 minus=evm(add(prod(u,diff(v,1)),prod(-1,v,diff(u,1))),D)
 return [tr(Dbase@(a@plus+b@minus)%p) for a,b in [(X1,X3),(X3,X2)]]
B4=basis(4)
V=select(B4,at_all(B4,T+[t]))
assert len(V)==5
pairs=list(combinations(range(5),2))
R0=np.array([[*lam(u,v),ev(jac(u,v),t)] for i,j in pairs for u,v in [(V[i],V[j])]])
print("Net",R0.tolist())
prodcols=[(i,j) for i in range(3) for j in range(i,3)]
def pf(i,j,k,l):
 def pair(a,b,c,d):
  u=R0[pairs.index((a,b))]
  v=R0[pairs.index((c,d))]
  return np.array([u[r]*v[s]+(u[s]*v[r] if r!=s else 0) for r,s in prodcols],dtype=np.int64)
 return (pair(i,j,k,l)-pair(i,k,j,l)+pair(i,l,j,k))%p
Pf=np.array([pf(*r) for r in combinations(range(5),4)])
assert rank(Pf)==5 and not np.any(Pf[:,5])
print("Five Pfaffians",Pf.tolist())
print("All marked data and both tangent ranks PASS")

S0=[prod(u,h) for u in [Q,R,hp(F,6)] for h in basis(3)]
E0=np.vstack((np.array(at_all(S0,T+K+L)),np.stack([evm(h,G).ravel() for h in S0]).T))
for k in K:
 E0=np.vstack((E0,np.kron(np.eye(3,dtype=np.int64),np.array([at(basis(3),k)]))))
 assert rank(E0)==29

points=T+K
for s in combinations(points,6):
 r=rank(at_all(basis(2),s))
 assert r>=5
 if r==5:
  z0=select(basis(2),at_all(basis(2),s))[0]
  assert rank(evm(z0,G))==10
assert all(rank(at_all(basis(2),s))==6 for s in combinations(points,7))
assert all(rank(at_all(basis(3),s))==9 for s in combinations(points,9))
# W*candidate - candidate-cubic*C is divisible by Z exactly on conic support, assuming fixed G.
Y=[prod(W,s) for s in S0]
den=[prod(Z,h) for h in basis(9)]
eq=np.array([vec(11,h) for h in Y+den],dtype=np.int64).T
base=np.vstack((eq,np.hstack((np.array(at_all(S0,points)),np.zeros((11,len(den)),dtype=np.int64)))))
def check_uniq(kpair):
 sub=[q for q in points if q not in kpair]
 nets=select(basis(3),at_all(basis(3),sub))
 if len(nets)!=1:return None
 Wp=nets[0]
 mats=[base]
 for k in kpair:
  m=np.kron(np.eye(3,dtype=np.int64),np.array([at(basis(3),k)]))
  mats.append(np.hstack((m,np.zeros((3,len(den)),dtype=np.int64))))
 big=np.vstack(mats)
 col=np.r_[vec(11,prod(Wp,C)),np.zeros(big.shape[0]-len(mons(11)),dtype=np.int64)]
 return rank(np.column_stack((big,col)))
r=[check_uniq(k) for k in combinations(points,2)]
assert r==[86]*54+[85]
print("Unique conic and recovery from every two-point trial PASS:",r[-1],r[0],len(r)-1)

vals=[ev(F,q) for q in T+K]
assert len(set(vals))==11
MF=evm(F,G)
I=np.eye(len(MF),dtype=np.int64)
assert all(rank(MF-I*u)==10 for u in vals)
pows=[I]
for _ in range(10):pows.append(pows[-1]@MF%p)
assert rank([u.ravel() for u in pows[:10]])==10
sep=ker(np.array([u.ravel() for u in pows]).T)
assert len(sep)==1 and sep[0][-1]==1
assert all(unit(add(F,{(0,0):-u}),D) for u in vals)
if len(sep)==1:
 m=evm(F,D)
 I=np.eye(len(m),dtype=np.int64);v=I*0
 for c0 in reversed(sep[0]):v=(m@v+c0*I)%p
 assert rank(v)==25
 print("The 21 function values are distinct and outside all critical values")

def var(a,b):
 c=add(prod(a,Q),prod(b,R))
 U=basis(3);V=basis(2)
 rows=[]
 for w in E:
  rows.append([ev(jac(A,B),w)*x for x in at(U,w)]+[0]*6 + [-ev(a,w)*ev(jac(W,B),w)+ev(b,w)*ev(jac(W,A),w)])
 k=0 if ev(diff(C,0),t) else 1
 rows.append([ev(diff(C,k),t)*x for x in at(U,t)]+[0]*6 + [-ev(c,t)*ev(diff(W,k),t)])
 for w in L:
  rows.append([ev(jac(Z,C),w)*x for x in at(U,w)]+[ev(jac(C,W),w)*x for x in at(V,w)]+[-ev(c,w)*ev(jac(Z,W),w)])
 n=ker(rows)
 h=next(v for v in n if v[-1])
 assert rank(rows)==14
 h=[int(v)*pow(int(h[-1]),-1,p)%p for v in h]
 w=lin(U,h[:10]);z=lin(V,h[10:16])
 def df(h,k,m,n):return add(prod(-1,m,jac(F,k)),prod(n,jac(F,h)))
 a0=[ev(df(C,W,c,w),q) for q in T]
 a1=[ev(df(A,B,a,b),q) for q in K]
 a2=rank(evm(df(C,Z,c,z),G))
 print("derivatives",a0,a1,a2)
 return all(a0+a1) and a2==10

assert var({(0,0):1},{(1,0):1})
print('Single odd valuations at all 21 labels: differential and separation checks PASS')
