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
Shift=symbols('Shift')
bvars=(A,B,U,F,G,Z,Shift)
R0f=QQ.frac_field(*bvars)
xyq,ep,fr=ring('ep,fr',R0f)
unk=xs+(q,)
rows=eqs+[lo[11]]
DD=2*U/5
origin={**R0,D:DD,V:A*U/5}
raw0={**origin,F:0,G:0,Z:0}
mat=Matrix([[cancel(r.diff(v).subs(raw0,simultaneous=True)) for v in unk] for r in rows])
# Substitute early center and P/F/G/Z scalings once; retain ordinary unk deltas.
us=symbols('u0:8')
vmap={P:symbols('ep'),F:symbols('fr')*F,G:symbols('fr')*G,Z:symbols('fr')*Z,D:DD+symbols('fr')**2*Shift}
vmap.update({u:origin[u]+du+(3*A*symbols('fr')**2*Shift if u==V else 0) for u,du in zip(unk,us)})
sp=symbols('ep fr')
polyrows=[]
for r in [*rows,lo[5]-B*H[17],H[17]]:
  p=Poly(expand(r.subs(vmap,simultaneous=True)),*us,*sp)
  polyrows.append([(mon,R0f.from_sympy(co)) for mon,co in p.terms() if mon[-2]<=5 and mon[-1]<=3])
def trunc(p): return xyq.from_dict({(i,j):c for (i,j),c in p.items() if i<=5 and j<=3})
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
for n in range(1,6):
 for k in range(4):
  vals=[ev(r).get((n,k),R0f.zero) for r in polyrows[:-2]]
  seq=[-sum(c*v for c,v in zip(row,vals)) for row in inv]
  for i,c in enumerate(seq):uv[i]+=ep**n*fr**k*c
cs,h0=[ev(row) for row in polyrows[-2:]]
print('MF747_C5_P0_TO_P4_FREEZE_JETS',cs.as_expr(),flush=True)
print('MF747_H17_P0_TO_P4_FREEZE_JETS',h0.as_expr(),flush=True)

assert all((i==5 or not c) for (i,j),c in cs.items())
print('MF747_WEIGHTED_EARLY_C4_THROUGH_FREEZE3_ZERO',flush=True)
assert cancel(cs.as_expr().subs(sp[1],0)-99*A*U*sp[0]**5/20)==0
print('MF748_WEIGHTED_EARLY_THROUGH_ORDER_SEVEN_AND_HALF',flush=True)
