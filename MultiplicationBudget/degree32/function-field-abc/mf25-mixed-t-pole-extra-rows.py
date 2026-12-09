"""Recheck all original t-slopes and the t-free row23 at the remaining cubic."""
from pathlib import Path
from pickle import load
from sympy import QQ,Poly,symbols
from sympy.polys.numberfields import minpoly
from sympy.polys.domains import QQ as DQQ
from sympy.polys.agca.extensions import FiniteExtension
from sympy.polys.rings import ring
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
fr,bb=load(open('/tmp/mf25-supra-mixed-pone-t-pole-odd3-survivor.pkl','rb'))
z=symbols('z')
J=FiniteExtension(Poly(sum(QQ.to_sympy(QQ(str(x)))*z**i for i,x in enumerate(fr)),z,domain=QQ).monic())
zz=J.convert(z)
def u0(c):return J.convert(QQ.to_sympy(QQ(str(c))))
bc=-sum((u0(c)*zz**i for i,c in enumerate(bb[0])),J.zero)/sum((u0(c)*zz**i for i,c in enumerate(bb[1])),J.zero)
def cv(D):
 def ev(p):return sum((u0(v)*bc**j*zz**k for (j,k),v in p.items()),J.zero)
 return ev(D.numer)/ev(D.denom)
R0=(x**27).rem(d)
rhs=[K.zero,coef(R0,11),coef(R0,7),coef(R0,3)-C8]
h0,k0=cv(h9),cv(h5)
assert k0+2*h0==J.zero
M=[]
for n,f in zip((0,2,3,4),rhs):
 a,l,i,u,v=map(cv,m[n][:5])
 M.append([a-2*l-2*h0*u,i,v,-cv(f)-u/3])
for j in range(3):
 t=next(k for k in range(j,len(M)) if M[k][j]);M[j],M[t]=M[t],M[j]
 c0=M[j][j];M[j]=[v/c0 for v in M[j]]
 for k in range(len(M)):
  if k!=j and M[k][j]:
   v=M[k][j];M[k]=[a-v*b for a,b in zip(M[k],M[j])]
assert not any(M[-1])
a0,i0,v0=[row[-1] for row in M[:3]]
u0s=J.one/3-2*h0*a0
l0=-2*a0
print('cubic exact low coordinates',h0,k0,a0,l0,i0,u0s,v0,flush=True)
raws=Path(__file__).with_name('mf25-strong-even-q-pole-leading.py').read_text()
from sympy import expand
F0=symbols('F')
hh=raws[:raws.index('for n,g in [(23,3)')]
hh=hh.replace('C[s,g]=-coeff(s,g)','C[s,g]=(F0 if (s,g)==(5,3) else 0)-coeff(s,g)')
exec(hh)
T,xq=ring('q',J)
vals=(J.one,zz,bc,h0,k0,a0,l0,i0,u0s,v0,J.zero,J.one)
syms=(p,r,b,h,k,a,l,i,u,v,Y,F0)
def subst(E):
 s0=T.zero
 for M,c1 in Poly(E,q,*syms,domain=QQ).terms():
  cc=u0(c1)
  for a1,d1 in zip(vals,M[1:]):
   if d1:cc*=a1**d1
  s0+=T.ground_new(cc)*xq**M[0]
 return s0
def mod(a,b):
 out=a.copy()
 while out and out.degree()>=b.degree():
  out-=T.ground_new(out.LC/b.LC)*xq**(out.degree()-b.degree())*b
 return out
gcd0=lambda a,b:a if not b else gcd0(b,mod(a,b))
E=[subst(coeff(9,3))]
for n,g in ((15,3),(17,1),(18,2),(19,3)):
 E.append(subst(Poly(coeff(32-n,g),t).coeff_monomial(t)))
from functools import reduce
print('t-pole high23 plus four t-slope rows',E,flush=True)
g0=reduce(gcd0,E)
print('common q-degree',g0.degree() if g0 else None,flush=True)
