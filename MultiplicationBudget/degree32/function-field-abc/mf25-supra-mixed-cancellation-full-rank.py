"""Full nine-row Jacobian; none of the five low coefficient directions eliminated."""
from pathlib import Path
from pickle import load,dump
from sympy import symbols,QQ,Poly,factor
F=symbols('F')
ss=Path(__file__).with_name('mf25-strong-even-q-pole-leading.py').read_text()
head=ss[:ss.index('for n,g in [(23,3)')]
head=head.replace('C[s,g]=-coeff(s,g)', 'C[s,g]=(F if (s,g)==(5,3) else 0)-coeff(s,g)')
exec(head)
raw={n:coeff(32-n,g) for n,g in [(17,1),(18,2),(19,3),(23,3),(15,3)]}
ps,rs,bs,qs,ts,hs,ks,axs,lxs,ixs,uxs,vxs,Ys,Fs=(p,r,b,q,t,h,k,a,l,i,u,v,Y,F)
ss=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(ss[:ss.index('from sympy import groebner')])
L,z=field('r',QQ)
B0=(3*z*z-4*z+1)/(2*z-3)
def cv(uv):
 if hasattr(uv,'numer'):uv=(dict(uv.numer),dict(uv.denom))
 def p(d):return sum(L(QQ(int(c.numerator),int(c.denominator)))*B0**j*z**k for (j,k),c in d.items())
 return L(p(uv[0]))/p(uv[1])
A,_=load(open('/tmp/mf25-supra-mixed-pone-affine-1.pkl','rb'))
s0=-z/28
V=[cv(a)+s0*cv(b) for a,b in A]
R=(x**27).rem(d)
source=[K.zero,coef(R,11),coef(R,7),coef(R,3)-C8]
J=[]
for i,y in zip((0,2,3,4),source):
 row=m[i][:5]
 bd=sum((cv(v.diff(b))*s for v,s in zip(row,V)),L.zero)+cv(y.diff(b))
 J.append([bd,L.zero,L.zero]+[cv(x) for x in row])
hx,kx=cv(h9),cv(h5)
Hd,Kd=cv(h9.diff(b)),cv(h5.diff(b))
Xs=(bs,rs,hs,ks,axs,lxs,ixs,uxs,vxs)
yv=(B0,z,hx,kx,*V)
def val(F):
 P=Poly(F.subs({ps:1,qs:0,ts:0,Ys:0,Fs:1}),*Xs,domain=QQ)
 out=L.zero
 for k,c in P.terms():
  u=L(c)
  for y,i in zip(yv,k):
   if i:u*=y**i
  out+=u
 return out
for n,F in raw.items():
 J.append([val(F.diff(bs))+val(F.diff(hs))*Hd+val(F.diff(ks))*Kd,
            val(F.diff(qs)),val(F.diff(ts)),*[val(F.diff(z)) for z in (axs,lxs,ixs,uxs,vxs)]])
from copy import deepcopy
def det(M):
 A=[v[:] for v in M];s=L.one
 for j in range(8):
  i=next((i for i in range(j,8) if A[i][j]),None)
  if i is None:return L.zero
  if i!=j:A[i],A[j]=A[j],A[i];s=-s
  d=A[j][j];s*=d
  for i in range(j+1,8):
   if A[i][j]:
    c=A[i][j]/d
    A[i]=[u-c*v for u,v in zip(A[i],A[j])]
 return s
N=[(-1)**j*det([row for i,row in enumerate(J) if i!=j]) for j in range(9)]
assert any(N)
from functools import reduce
common=reduce(lambda u,v:u.gcd(v),(m.numer for m in N if m))
print('full rank-drop numerator gcd over Q[r]',factor(common.as_expr()),flush=True)
print('all needed coefficient denominators lcm',factor(reduce(lambda a,b:a.lcm(b),(x.denom for row in J for x in row)).as_expr()),flush=True)
def conv(x):return (dict(x.numer),dict(x.denom))
dump(([[conv(v) for v in row] for row in J],[conv(v) for v in N]),open('/tmp/mf25-supra-mixed-cancellation-full-rank.pkl','wb'))
