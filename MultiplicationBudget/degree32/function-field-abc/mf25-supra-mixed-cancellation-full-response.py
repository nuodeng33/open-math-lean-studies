"""Project the two first perturbations to the conormal of the leading curve."""
from pathlib import Path
from pickle import load
from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy import QQ,factor
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
L,r0=field('r',QQ)
b0=(3*r0*r0-4*r0+1)/(2*r0-3)
def cv(x):
 if hasattr(x,'numer'):x=(dict(x.numer),dict(x.denom))
 def pol(d):return sum(L(QQ(int(c.numerator),int(c.denominator)))*b0**j*r0**k for (j,k),c in d.items())
 return L(pol(x[0]))/pol(x[1])
S,X=ring('X',L)
c=S.ground_new
d=X**12+X**8+c(r0)*X**4+c(b0)
Q,R=(X**32).div(d)
g=lambda f,n:f.get((n,),L.zero)
R29=(X**29).rem(d)
dh,dk=(((-g(R29,9))*cv(w11)-(g(R,8)-g(R29,5))*cv(w01))/cv(detW),
       ((g(R,8)-g(R29,5))*cv(w00)+g(R29,9)*cv(w10))/cv(detW))
h,k=cv(h9),cv(h5)
H=c(h)*X**9+c(k)*X**5+X
Hw=c(dh)*X**9+c(dk)*X**5
Z,_=(-H*Q).div(d)
Zw,_=(X**29-Hw*Q).div(d)
A,_=load(open('/tmp/mf25-supra-mixed-pone-affine-1.pkl','rb'))
s0=-r0/28
a,l,i,u,v=(cv(A0)+s0*cv(A1) for A0,A1 in A)
E2=c(a)*X**10+c(l)*X**6+c(i)*X**2
J,_=(-E2*Q).div(d)
Jk,Rk=(-H*Z).div(d)
Tk=(-H*Jk).rem(d)
Tw=(-Hw*J-E2*Zw).rem(d)
Kdr=[g(Rk,6),g(Tk,11),g(Tk,7),g(Tk,3)]
Wdr=[L.zero,g(Tw,11),g(Tw,7),g(Tw,3)-(6*a*dh-2*a)*g(R,8)]
def solve(y):
 out=[[cv(m[i0][j]) for j in (0,2,3,4)]+[-v0] for i0,v0 in zip((0,2,3,4),y)]
 for j in range(4):
  i=next(i for i in range(j,4) if out[i][j]);out[j],out[i]=out[i],out[j]
  c=out[j][j];out[j]=[x/c for x in out[j]]
  for i in range(4):
   if i!=j and (c:=out[i][j]):
    out[i]=[x-c*v for x,v in zip(out[i],out[j])]
 return [f[-1] for f in out]
T,E=ring('e',L)
def zz(x):return T.ground_new(x)
def high(mode):
 aa=ii=uu=vv=L.zero
 D={(0,0):T.one,(4,0):T.one,(8,0):zz(r0),(12,0):zz(b0),
    (3,1):zz(h)+(zz(dh)*E if mode=='omega' else 0),
    (7,1):zz(k)+(zz(dk)*E if mode=='omega' else 0),
    (11,1):T.one,(2,2):zz(a)+zz(aa)*E,(6,2):zz(l),
    (10,2):zz(i)+zz(ii)*E,(5,3):zz(u)+zz(uu)*E,(9,3):zz(v)+zz(vv)*E}
 C={(0,0):T.one};P={(0,0):T.one}
 def coeff(n,k):
  v=T.zero
  for (a,i),x in D.items():
   for (b,j),y in C.items():
    l=k-i-j
    if l<0:continue
    z=P.get((n-a-b,l),T.zero)
    if not z:continue
    fact=(i,j,l).count(1)>=2
    if fact and mode!='kappa':continue
    v+=x*y*z*(E if fact else T.one)
  return v.rem(E**2)
 for s in range(1,13):
  for g in range(4):
   if (s+g)%4:continue
   if s in (8,10,11,12):
    if s==8:C[s,g]=T.zero
    P[s,g]=-coeff(s,g)
   else:
    d0=D.get((s,g),T.zero)
    if s<=7:C[s,g]=(E if (s,g)==(3,1) and mode=='omega' else T.one if (s,g)==(5,3) else T.zero)-coeff(s,g)-d0
    P[s,g]=d0
 rows=[coeff(32-n,g) for n,g in [(17,1),(18,2),(19,3),(23,3),(15,3)]]
 assert all(not w.get((0,),L.zero) for w in rows)
 return [w.get((1,),L.zero) for w in rows]

from functools import reduce
M,N=load(open('/tmp/mf25-supra-mixed-cancellation-full-rank.pkl','rb'))
def load1(k):
 def p(F):return sum(L(QQ(int(x.numerator),int(x.denominator)))*r0**i for (i,),x in F.items())
 return p(k[0])/p(k[1])
N=list(map(load1,N))
D=Kdr+high('kappa')
__import__('pickle').dump([(dict(x.numer),dict(x.denom)) for x in (D+[g(Rk,10)])],open('/tmp/mf25-cancellation-raw-kappa.pkl','wb'))
f=sum((x*y for x,y in zip(N,D)),L.zero)
print('full conormal kappa projection',factor(f.as_expr()),flush=True)
print('cancel rank-drop gcd for inspection',factor((f/(3*r0**3-12*r0**2+17*r0-6)).as_expr()),flush=True)
print('base coefficient denominators', [factor(x.as_expr()) for x in (a,l,i,u,v)],flush=True)
