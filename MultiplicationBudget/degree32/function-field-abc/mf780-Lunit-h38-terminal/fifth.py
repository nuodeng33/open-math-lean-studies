import sys,pickle
from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,S,La,Kap,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
q,t,Z=symbols('q t Z')
raw,_,_,_,ys=pickle.load(open('fast-q-exact-high.pkl','rb'))
source=(scope/'mf693-fast-q-frozen-source/low-jacobian.py').read_text()
source=source.replace("p0=Path(__file__).with_name('high.py')",f"p0=Path({str(scope/'mf693-fast-q-frozen-source/high.py')!r})")
source=source.replace('Out[n]=expand(sum(l0))','Out[n]=expand(sum(c*prod(x**j for x,j in zip(vs,e)) for e,c in out.items()))')
env={'__file__':str(scope/'mf693-fast-q-frozen-source/high.py')}
exec(source,env)
F,G=ys[2],ys[5]
late={v:0 for n,v in ys.items() if n not in (2,3,5)};late[Kap]=0
H={}
for n,r in raw.items():
    base=3 if n in (17,18,15) else 1
    z=[]
    for (a,b),c in Poly(r,W,S).terms():
        assert base-a-3*b>=0,(n,a,b)
        z.append(c*q**(base-a-3*b)*t**b)
    H[n]=expand(sum(z).subs(late,simultaneous=True))
low={n:p.subs(late,simultaneous=True) for n,p in env['Out'].items()}

from sympy import QQ, Rational
from sympy.polys.rings import ring
Q=symbols('Q')
field=QQ.frac_field(A,B,U,F,G,Z,Q)
RR,a,b=ring('ep,fr',field)
delta=7*F*U-8*G
X=(R,K,I,J,V,t,La)
Es=[low[6],H[19],low[10]-Z*low[9],low[3],H[23],H[18],H[17]]
C=low[9]-B*H[15]/2
C2=low[7]+(8*A-4*F-U*Z)*low[9]/4
aux=[H[15],low[11],C,C2,low[5]]
Dstar=-a*b*RR(delta/144)
base={P:a,q:a**4*RR(Q/B),D:Dstar,F:b*RR(F),G:b*RR(G),Z:b*RR(Z)}
base.update({v:RR.zero for v in X});base[V]=3*Dstar
vrs=tuple(base)
loc={v:0 for v in vrs}
M=Matrix([[r.diff(v).subs(loc,simultaneous=True) for v in X] for r in Es])
mi=[[field.from_sympy(c) for c in row] for row in M.inv(method='DM').tolist()]
compiled=[[(mm,field.from_sympy(cc)) for mm,cc in Poly(pol,*vrs).terms()]
          for pol in [*Es,*aux]]
def cap(z):
 return RR.from_dict({(i,j):c for (i,j),c in z.items() if i<=5 and j<=1})
def allpows():
 out=[]
 for i,v in enumerate(vrs):
  n=max(m[i] for r in compiled for m,c in r)
  row=[RR.one]
  for _ in range(n): row.append(cap(row[-1]*base[v]))
  out.append(row)
 return out
def evalrows(rows,pp):
 out=RR.zero
 for mm,c in rows:
  y=RR(c)
  for i,k in enumerate(mm):
   if k:y=cap(y*pp[i][k])
   if not y:break
  out+=y
 return out
print('MF777_SETUP',[len(x) for x in compiled],flush=True)
for i in range(6):
 for j in range(2):
  if i==j==0:continue
  pp=allpows()
  vals=[evalrows(r,pp).get((i,j),field.zero) for r in compiled[:len(X)]]
  for x,row in zip(X,mi):
   base[x]-=a**i*b**j*sum(c*v for c,v in zip(row,vals))
 print('MF777_SOLVED_GEOM',i,flush=True)
pp=allpows()
for n,r in zip(('H15','L11','C9','C79','L5'),compiled[-len(aux):]):
 print('MF777_FULL_FIRST_FREEZE',n,factor(evalrows(r,pp).as_expr()),flush=True)
term=evalrows(compiled[-3],pp)
assert term == -a**5*b*RR((Q-3)*delta/12)
assert Rational(3,12)-Rational(5,18)/12==Rational(49,216)
print('MF780_LUNIT_C79_FIFTH_FIRST_FREEZE_OK',flush=True)
