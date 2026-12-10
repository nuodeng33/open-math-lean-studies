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
from sympy import QQ
from sympy.polys.rings import ring
pdir,qdir=symbols('pdir qdir')
field=QQ.frac_field(A,B,U,F,G,Z)
rr,ep,fr=ring('ep,fr',field)
ep0,fr0=symbols('ep fr')
xs=(R,K,I,J,V,t,La)
piv=[low[6],H[19],low[10]-Z*low[9],low[3],H[23],H[18],H[17]]
base={v:0 for v in (*xs,A,P,q,F,G,Z,D)}
Mx=Matrix([[cancel(r.diff(v).subs({k:y for k,y in base.items() if k not in (F,G,Z,A)},simultaneous=True)) for v in xs] for r in piv]);Mi=Mx.inv(method='DM')
us=symbols('u0:7')
sh=-ep0*(7*F*U-8*G)/144
sub={D:sh,P:ep0,q:0,**{v:(s+3*sh if v==V else s) for v,s in zip(xs,us)}}
extra=[H[15],low[7],low[11],low[9],low[5]]
ps=[]
for r in [*piv,*extra]:
 f=Poly(expand(r.subs(sub,simultaneous=True)),*us,ep0,fr0)
 ps.append([(m,field.from_sympy(c)) for m,c in f.terms() if m[-2]<=4 and m[-1]<=1])
ss=[rr.zero for v in xs]
def tr(t):return rr.from_dict({(i,j):c for (i,j),c in t.items() if i<=4 and j<=1})
def ev(t):
 out=rr.zero
 for m,c in t:
  a=ep**m[-2]*fr**m[-1]*c
  for i,d in enumerate(m[:-2]):
   if d:a=tr(a*ss[i]**d)
   if not a:break
  out+=a
 return tr(out)
mi=[[field.from_sympy(Mi[i,j]) for j in range(len(xs))] for i in range(len(xs))]
for n in range(1,5):
 for k in (0,):
  vals=[ev(r).get((n,k),field.zero) for r in ps[:len(xs)]]
  ret=[-sum(x*y for x,y in zip(row,vals)) for row in mi]
  for i,v in enumerate(ret):ss[i]+=ep**n*fr**k*v
for name,r in zip(('h15','l7','l11','l9','l5'),ps[-len(extra):]):
 print('MF755_LUNIT_RECENTERED_AXIS',name,factor(ev(r).as_expr()),flush=True)
print('MF755_LUNIT_RECENTERED_AXIS lambda',factor(ss[xs.index(La)].as_expr()),flush=True)
# Exact first geometric L11 recovery, with D not specialized.
origin={A:A,R:0,P:0,K:0,I:0,J:0,V:3*D,q:0,t:0,La:0}
at=lambda x:cancel(x.subs(origin,simultaneous=True))
MM=Matrix([[at(r.diff(v)) for v in xs] for r in piv])
ppc=Matrix([[at(r.diff(v)) for v in (P,q)] for r in piv])
der=-MM.inv(method='DM')*ppc
eq=low[11]
c=Matrix([[at(eq.diff(v)) for v in (P,q)]])+Matrix([[at(eq.diff(v)) for v in xs]])*der
print('MF756_LUNIT_LOW11_FIRST_EXACT',tuple(map(factor,c)),flush=True)
del0=7*F*U-8*G
epSym=ep0
jH=ev(ps[-len(extra)]).as_expr()
j11=ev(ps[-len(extra)+2]).as_expr()
assert cancel(c[0])==0
assert cancel(c[1]-B*(960*A*D-360*D*F-del0)/12)==0
assert cancel(jH-5*epSym**4*del0*(360*A*U-173*F*U+64*G)/(432*U))==0
assert cancel(j11-5*epSym**4*del0/216)==0
assert cancel(ss[xs.index(La)].as_expr()-20*epSym**4*del0/(27*U))==0
print('MF756_L_UNIT_THREE_EIGHTHS_DEEP_FOURTH_CERTIFIED',flush=True)
