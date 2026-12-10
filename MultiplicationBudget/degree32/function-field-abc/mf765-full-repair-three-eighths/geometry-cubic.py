from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,low=pickle.load(open('mf824-q-falls-low-D-fixed.pkl','rb'))
F,G=ys[2],ys[5]
late={z:0 for n,z in ys.items() if n not in (2,3,5)}
late[K0]=0
H={n:expand(z.subs(late,simultaneous=True)) for n,z in H.items()}
lo={n:expand(z.subs(late,simultaneous=True)) for n,z in low.items()}
for n in (17,18,15):
 assert Poly(H[n],W).degree()<=1
 H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
free0={R:0,P:0,I:0,J:0,q:0,t:0,L:0,F:0,G:0,Z:0}
eqs=[H[j] for j in (17,18,23,15,19)]+[lo[7],lo[10]-Z*lo[9],lo[11]]
print('double-zero a-unit base and rows',[(n,factor(r.subs(free0,simultaneous=True))) for n,r in zip((17,18,23,15,19,7,10,11),eqs)],flush=True)
geom=(R,P,I,J,q,t,L,F,G)
R0={R:0,P:0,I:0,J:0,q:0,t:0,L:0,K:0,V:A*(3*D-U)}
xs=(K,V,t,I,J,L,R)
eqs=[H[19],H[23],H[18],lo[7],lo[10]-Z*lo[9],4*H[17]+H[15],lo[6]]
def at(e):return cancel(e.subs(R0,simultaneous=True))
assert all(at(r)==0 for r in eqs+[H[17],lo[11]])
M=Matrix([[at(row.diff(x)) for x in xs] for row in eqs])
M0=M.subs({F:0,G:0,Z:0},simultaneous=True)
assert cancel(M0.det()-5184*A**5*B**3*U)==0
print('DOUBLE_ZERO_AUNIT_FULL_DET',factor(M0.det()),flush=True)
# The two unscaled high rows H18 and H17+H15 carry no direct linear P,q term;
# first recovery sensitivities of the important t and lambda vanish with F,G,Z arbitrary.
present=tuple(x for x in xs if x not in (t,L))
for r in [H[18],4*H[17]+H[15],H[17]]:
    assert all(at(r.diff(x))==0 for x in (*present,P,q))
m2=Matrix([[at(r.diff(x)) for x in (t,L)] for r in (H[18],4*H[17]+H[15])])
print('DOUBLE_ZERO_AUNIT_T_LAMBDA_LINEAR',m2,flush=True)
assert cancel(m2.det().subs({F:0,G:0,Z:0},simultaneous=True)-9*A**3*U)==0
# Coefficients in P to fourth and in frozen directions to first.
from sympy import QQ
from sympy.polys.rings import ring
pdir,qdir=symbols("pdir qdir")
bvars=(A,B,U,F,G,Z,pdir,qdir)
R0f=QQ.frac_field(*bvars)
xyq,ep,fr=ring('ep,fr',R0f)
unk=xs
rows=eqs
DD=3*U/8
origin={**R0,D:DD,V:A*U/8}
raw0={**origin,F:0,G:0,Z:0}
mat=Matrix([[cancel(r.diff(v).subs(raw0,simultaneous=True)) for v in unk] for r in rows])
# Substitute early center and P/F/G/Z scalings once; retain ordinary unk deltas.
us=symbols('u0:8')
vmap={P:symbols('ep')*pdir,q:symbols('ep')*qdir,F:symbols('fr')*F,G:symbols('fr')*G,Z:symbols('fr')*Z,D:DD}
vmap.update({u:origin[u]+du for u,du in zip(unk,us)})
sp=symbols('ep fr')
polyrows=[]
extras=[H[17],lo[11],lo[3],lo[5]-B*H[17],lo[9]]
for r in [*rows,*extras]:
  p=Poly(expand(r.subs(vmap,simultaneous=True)),*us,*sp)
  polyrows.append([(mon,R0f.from_sympy(co)) for mon,co in p.terms() if mon[-2]<=3 and mon[-1]<=1])
def trunc(p): return xyq.from_dict({(i,j):c for (i,j),c in p.items() if i<=3 and j<=1})
zero=xyq.zero
uv=[zero for _ in unk]
def ev(poly):
 out=zero
 for mon,c in poly:
  v=ep**mon[-2]*fr**mon[-1]*c
  for j,idx in enumerate(mon[:-2]):
   if idx:v=trunc(v*uv[j]**idx)
   if not v:break
  out+=v
 return trunc(out)
im=mat.inv(method='DM')
inv=[[R0f.from_sympy(im[i,j]) for j in range(len(unk))] for i in range(len(unk))]
for n in range(1,4):
 for k in (0,1):
  vals=[ev(r).get((n,k),R0f.zero) for r in polyrows[:-len(extras)]]
  seq=[-sum(c*v for c,v in zip(row,vals)) for row in inv]
  for i,c in enumerate(seq):uv[i]+=ep**n*fr**k*c

for name,res in zip(('h17','l11','l3','l5_minus_bh17','l9'),map(ev,polyrows[-len(extras):])):
 print('MF734_FROZEN_GEOMETRIC_JETS',name,factor(res.as_expr()),flush=True)
print('MF734_FROZEN_GEOMETRIC_JETS lambda',factor(uv[unk.index(L)].as_expr()),flush=True)

dlt=7*F*U-8*G
ex=lambda r: r.as_expr()
assert cancel(ex(ev(polyrows[-len(extras)])) + sp[0]**3*sp[1]*(pdir-qdir)*dlt*(5*pdir**2-10*pdir*qdir+3*qdir**2)/48)==0
assert cancel(ex(ev(polyrows[-len(extras)+1]))+B*sp[0]*sp[1]*qdir*dlt/12+5*A*sp[0]**3*sp[1]*(pdir-qdir)**3*dlt/144)==0
assert cancel(ex(uv[unk.index(L)])+5*sp[0]**3*sp[1]*(pdir-qdir)**3*dlt/(18*A**2*U))==0
print('MF736_DEEP_THREE_EIGHTHS_CUBIC_CANCEL_VERIFIED',flush=True)
# All-order early parameters for the first q guard (not just its frozen 1-jet).
vfirst=-M.inv(method='DM')*Matrix([[at(r.diff(v)) for v in (P,q)] for r in eqs])*Matrix([P,q])
r11=lo[11]
g11=Matrix([[at(r11.diff(v)) for v in xs]])
first11=at(r11.diff(P))*P+at(r11.diff(q))*q+(g11*vfirst)[0]
assert cancel(first11+2*B*q*(45*D*F-120*D-16*F*U-G+45*U)/3)==0
print('MF736_LOW11_EXACT_FIRST_Q_GUARD_CERTIFIED',flush=True)
