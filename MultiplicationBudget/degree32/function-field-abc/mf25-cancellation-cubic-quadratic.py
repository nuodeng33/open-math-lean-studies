"""Quadratic kernel jet and r-drift on the true cubic rank-drop point."""
from pathlib import Path
from pickle import load,dump
from sympy import QQ,Poly,symbols
F=symbols('F')
ss=Path(__file__).with_name('mf25-strong-even-q-pole-leading.py').read_text()
head=ss[:ss.index('for n,g in [(23,3)')]
head=head.replace('C[s,g]=-coeff(s,g)', 'C[s,g]=(F if (s,g)==(5,3) else 0)-coeff(s,g)')
exec(head)
HIG={n:coeff(32-n,g) for n,g in [(17,1),(18,2),(19,3),(23,3),(15,3)]}
syms=(b,q,t,h,k,a,l,i,u,v)
fs,ps,rs,ys=F,p,r,Y
s=Path(__file__).with_name('mf25-supra-mixed-cancellation-cubic-kernel.py').read_text()
exec(s[:s.index('print(\'kernel b,q')])
from sympy.polys.rings import ring
D,eps=ring('eps',G)
d0=D.ground_new
Bv=ev(B0)
rval=G.unit
v0=[-3*z/56,-z/28,-z*z/56,L(-3)/28,L(-1)/28]
def poly2(v):
 return d0(ev(cv(v)))+d0(ev(cv(v.diff(b)))*V[0])*eps+d0(ev(cv(v.diff(b).diff(b)))*V[0]**2/2)*eps**2
dir=[d0(ev(v))+d0(u)*eps for v,u in zip(v0,V[3:])]
D0=(x**27).rem(d)
src=[K.zero,coef(D0,11),coef(D0,7),coef(D0,3)-C8]
loads=[]
for i0,y in zip((0,2,3,4),src):
 lowjet=sum((poly2(u)*v for u,v in zip(m[i0],dir)),D.zero)+poly2(y)
 loads.append(lowjet.get((2,),G.zero))
r10jj=sum((poly2(u)*v for u,v in zip(m[1],dir)),D.zero).get((2,),G.zero)
values=[d0(Bv)+d0(V[0])*eps,d0(V[1])*eps,d0(V[2])*eps,poly2(h9),poly2(h5),*dir]
for w in HIG.values():
 P=Poly(w.subs({fs:1,ps:1,rs:Symbol('RVAR'),ys:0}),*syms,Symbol('RVAR'),domain=QQ)
 out=D.zero
 for M,c in P.terms():
  v=d0(G.convert(c))
  for u,k in zip([*values,d0(G.unit)],M):
   if k:v=(v*u**k).rem(eps**3)
  out+=v
 assert not out.get((0,),G.zero) and not out.get((1,),G.zero)
 loads.append(out.get((2,),G.zero))
fss=loads+[r10jj]
def rec(y):
 def p(F):return sum(L(QQ(int(v.numerator),int(v.denominator)))*z**k for (k,),v in F.items())
 return L(p(y[0]))/p(y[1])
fr=[sum((ev(rec(x).diff(z))*v for x,v in zip(row,V)),G.zero) for row in mat]
fr.append(sum((ev(x.diff(z))*v for x,v in zip(r10,V)),G.zero))
fk=[ev(x) for x in load(open('/tmp/mf25-cancellation-raw-kappa.pkl','rb'))]
J=J+[[ev(x) for x in r10]]
Aug=[row+[a,b,c] for row,a,b,c in zip(J,fr,fss,fk)]
k=0
for j in range(8):
 i=next((i for i in range(k,10) if Aug[i][j]),None)
 if i is None:continue
 Aug[k],Aug[i]=Aug[i],Aug[k]
 p=Aug[k][j];Aug[k]=[x/p for x in Aug[k]]
 for i in range(10):
  if i!=k and (u:=Aug[i][j]):Aug[i]=[a-u*b for a,b in zip(Aug[i],Aug[k])]
 k+=1
assert k==7
print('reduced rows: r-drift*kernel, kernel-square, kappa',flush=True)
for row in Aug[k:]:print([G.to_sympy(v) for v in row[8:]],flush=True)
a,b=Aug[k],Aug[k+1]
minor=a[8]*b[9]-a[9]*b[8]
assert minor
assert not Aug[k+2][8] and not Aug[k+2][9] and Aug[k+2][10]
print('two compatibility columns invertible; R10 quadratic and drift coefficients zero',flush=True)
