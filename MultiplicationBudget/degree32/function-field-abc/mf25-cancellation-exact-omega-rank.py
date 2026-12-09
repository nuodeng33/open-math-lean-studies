"""Exact rank and R10 on the whole omega cancellation family."""
from pathlib import Path
from sympy import QQ, Poly, symbols, factor
from sympy.polys.fields import field
from sympy.polys.rings import ring
from pickle import dump
K,B,R=field('b,r',QQ)
L,z,w=field('r,w',QQ)
B0=(3*z*z-4*z+1)/(2*z-3)
S,x=ring('x',K);c=S.ground_new
d=x**12+x**8+c(R)*x**4+c(B)
Q,F=(x**32).div(d)
def co(f,n):return f.get((n,),K.zero)
D0=(x**29).rem(d)
C8=co(F,8)
def highodd(j):return (-x**j*Q).rem(d)
a00,a01=[co(highodd(j),9) for j in (9,5)]
a10,a11=co(highodd(9),5)+2*C8,co(highodd(5),5)
det=a00*a11-a01*a10
def Hk(w0):
 b0=-co(highodd(1),9)-w0*co(D0,9)
 b1=-co(highodd(1),5)+w0*(C8-co(D0,5))
 return (b0*a11-b1*a01)/det,(a00*b1-a10*b0)/det
def lowcols(w0):
 h,k=Hk(w0)
 H=c(h)*x**9+c(k)*x**5+x
 Q1=(w0*x**29-H*Q).div(d)[0]
 def lower(E=S.zero,U=S.zero,F0=0):
  Q2,R2=(-E*Q).div(d)
  R3=(F0*x**27-H*Q2-E*Q1-U*Q).rem(d)
  c6=-2*co(E,10);c3=F0-2*co(U,7)+(6*h-2*w0)*co(E,10)
  return [co(R2,6)-c6*C8,co(R3,11),co(R3,7),co(R3,3)-c3*C8,co(R2,10)]
 return list(map(list,zip(lower(E=x**10),lower(E=x**6),lower(E=x**2),lower(U=x**7),lower(U=x**3),lower(F0=1))))
def cv(p):
 def f(N):
  ans=L.zero
  for (i,j),a0 in N.items():ans+=L(a0)*B0**i*z**j
  return ans
 return f(p.numer)/f(p.denom)
def lin(a,b,der=False):
 if der:a,b=a.diff(B),b.diff(B)
 return cv(a)+w*cv(b-a)
m0,m1=lowcols(0),lowcols(1)
h0,k0=Hk(0);h1,k1=Hk(1)
h,k=lin(h0,h1),lin(k0,k1)
hd,kd=lin(h0,h1,True),lin(k0,k1,True)
U=[v0/(7*(z*w-8)) for v0 in [3*z,2*z,z*z,L(6),L(2)]]
J=[]
for row0,row1 in zip(m0,m1):
 a=[lin(x,y) for x,y in zip(row0,row1)]
 D=[lin(x,y,True) for x,y in zip(row0,row1)]
 assert sum((u*v for u,v in zip(a,U)),L.zero)+a[-1]==0
 J.append([sum((u*v for u,v in zip(D,U)),L.zero)+D[-1],L.zero,L.zero,*a[:5]])
r10=J.pop()
print('built low',flush=True)
W,F0=symbols('W F0')
ss=Path(__file__).with_name('mf25-strong-even-q-pole-leading.py').read_text()
head=ss[:ss.index('for n,g in [(23,3)')]
head=head.replace('C[s,g]=-coeff(s,g)', 'C[s,g]=(F0 if (s,g)==(5,3) else W if (s,g)==(3,1) else 0)-coeff(s,g)')
exec(head)
raw=[coeff(32-n,g) for n,g in [(17,1),(18,2),(19,3),(23,3),(15,3)]]
XX=(b,r,h,k,a,l,i,u,v,W)
hv,kv=lin(h0,h1),lin(k0,k1)
vv=(B0,z,hv,kv,*U,w)
def val(E):
 P=Poly(E.subs({p:1,q:0,t:0,Y:0,F0:1}),*XX,domain=QQ)
 out=L.zero
 for ks,c0 in P.terms():
  u0=L(c0)
  for v0,i0 in zip(vv,ks):
   if i0:u0*=v0**i0
  out+=u0
 return out
for E in raw:
 assert not val(E)
 J.append([val(E.diff(b))+val(E.diff(h))*hd+val(E.diff(k))*kd,
  val(E.diff(q)),val(E.diff(t)),*[val(E.diff(x)) for x in (a,l,i,u,v)]])
J.append(r10)
import pickle
class RationalPickle(pickle.Unpickler):
 def find_class(self,mod,name):
  if (mod,name)!=('flint.types.fmpq','fmpq'):
   return super().find_class(mod,name)
  return QQ
old,_=RationalPickle(open('/tmp/mf25-supra-mixed-cancellation-full-rank.pkl','rb')).load()
def get0(N):
 ans=L.zero
 for (i,j),v in N.items():
  if not j:ans+=L(v)*z**i
 return ans
def small(N):
 a,b=N
 return sum((L(v)*z**i for (i,),v in a.items()),L.zero)/sum((L(v)*z**i for (i,),v in b.items()),L.zero)
assert all(get0(x.numer)/get0(x.denom)==small(y) for R0,R1 in zip(J,old) for x,y in zip(R0,R1))
def conv(x):return dict(x.numer),dict(x.denom)
dump([[conv(x) for x in row] for row in J],open('/tmp/mf25-cubic-exact-omega-rank.pkl','wb'))
print('built all exact rows, with omega-zero cross-check',flush=True)
# Eliminate the same 7 directions as quadratic calculation. Pivot only on units at P3,w=0.
P3=3*z**3-12*z**2+17*z-6
def isunit(v):
 n=get0(v.numer);d=get0(v.denom)
 return bool(n and d and not (n/P3).denom.is_ground)
cnt=0
for j in range(8):
 i0=next((i for i in range(cnt,9) if isunit(J[i][j])),None)
 if i0 is None:continue
 J[cnt],J[i0]=J[i0],J[cnt]
 v0=J[cnt][j];J[cnt]=[u/v0 for u in J[cnt]]
 for i0 in range(cnt+1,10):
  v0=J[i0][j]
  if v0:J[i0]=[u-v0*v for u,v in zip(J[i0],J[cnt])]
 cnt+=1
 print('pivot',j,cnt,flush=True)
assert cnt==7
assert all(sum(bool(v) for v in row)<=1 for row in J[7:])
N=[next((v for v in row if v),L.zero) for row in J[7:]]
for i0,v0 in enumerate(N):print(i0, factor(v0.numer.as_expr()),flush=True)
from functools import reduce
G=reduce(lambda a,b:a.gcd(b),(v.numer for v in N[:2] if v))
print('gcd',factor(G.as_expr()),flush=True)
assert all(v and (v/P3).numer and isunit(v/P3) for v in N[:2])
assert N[2]==0
print('R10 vanishes on gcd',not N[2] or not N[2].numer.rem(G),flush=True)
