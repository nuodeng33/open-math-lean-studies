"""Exact nineteenth-degree residue test for the new t-eliminated q-pole row."""
from pathlib import Path
from pickle import load
from sympy import QQ,Poly,symbols
from sympy.polys.agca.extensions import FiniteExtension
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
fr,bb=load(open('/tmp/mf25-supra-mixed-pone-q-tau-nonzero-odd19-survivor.pkl','rb'))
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
a0=-J.one/(120*h0); l0=a0*k0/h0; u0s=J.one*7/20
M=[]
for n,f in zip((0,2,3,4),rhs):
 a,l,i,u,v=map(cv,m[n][:5])
 M.append([i,v,-cv(f)-a*a0-l*l0-u*u0s])
for j in range(2):
 t=next(k for k in range(j,len(M)) if M[k][j]);M[j],M[t]=M[t],M[j]
 c0=M[j][j];M[j]=[v/c0 for v in M[j]]
 for k in range(len(M)):
  if k!=j and M[k][j]:
   v=M[k][j];M[k]=[a-v*b for a,b in zip(M[k],M[j])]
assert not any(any(row) for row in M[2:])
i0,v0=[row[-1] for row in M[:2]]
s0=(-18*a0*h0+3*a0*k0+3*h0*l0+3*v0-1)
test=s0-(2*h0+k0)/(5*h0)
print('19-degree cubic-tail compatibility nonzero?',bool(test),flush=True)
print('exact residue discrepancy:',test,flush=True)
