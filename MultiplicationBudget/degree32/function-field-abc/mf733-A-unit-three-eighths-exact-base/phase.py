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
col=(P,q)
rows=eqs
Mi=M.inv(method='DM')
g=symbols('g')
v1=-Mi*Matrix([[at(r.diff(v)) for v in col] for r in rows])*Matrix(col)
v1=list(map(factor,v1))
def germ(f,cs,n):
 sub={P:g*P,q:g*q,**{y:R0[y]+sum(g**(j+1)*a[i] for j,a in enumerate(cs)) for i,y in enumerate(xs)}}
 return factor(expand(f.subs(sub,simultaneous=True)).coeff(g,n))
v2=-Mi*Matrix([germ(r,[v1],2) for r in rows])
freeze0={F:0,G:0,Z:0}
c0={D:3*U/8,**freeze0}
for k,r in [(17,H[17]),(11,lo[11]),(3,lo[3]),(5,lo[5]),(9,lo[9])]:
 z=factor(germ(r,[v1],2)+(Matrix([[at(r.diff(y)) for y in xs]])*v2)[0])
 if k==17:
  assert cancel(z.subs(D,3*U/8))==0
  assert cancel(z.diff(D).subs(c0,simultaneous=True)+5*A*(3*(P-q)**2+q**2))==0
  print("MF727_H17_EXACT_QUADRATIC_DELTA_FACTOR",z,flush=True)
 print('MF725_AUNIT_3OVER8_QUADRATIC',k,'base',factor(z.subs(c0,simultaneous=True)),
       'dD',factor(z.diff(D).subs(c0,simultaneous=True)),
       'freeze',factor(sum(z.diff(v).subs(c0,simultaneous=True)*v for v in (F,G,Z))),flush=True)
z=factor(v2[xs.index(L)])
assert cancel(z.subs(D,3*U/8))==0
assert cancel(z.diff(D).subs(c0,simultaneous=True)+40*(3*(P-q)**2+q**2)/(3*A*U))==0
print('MF725_AUNIT_3OVER8_LAMBDA_QUAD',z,'freeze',factor(sum(z.diff(v).subs(c0,simultaneous=True)*v for v in (F,G,Z))),flush=True)
sr=[list(map(factor,Matrix(v).subs(c0,simultaneous=True))) for v in (v1,v2)]
Mi0=M.subs(c0,simultaneous=True).inv(method='DM')
# Base substitutions need D in the parametric V offset as well; use scratch variant.
def gl(f,cs,n):
 sub={P:g*P,q:g*q,**{y:(R0[y].subs(c0,simultaneous=True) if hasattr(R0[y],'subs') else 0)+sum(g**(j+1)*a[i] for j,a in enumerate(cs)) for i,y in enumerate(xs)}}
 return factor(expand(f.subs(c0,simultaneous=True).subs(sub,simultaneous=True)).coeff(g,n))
v3=-Mi0*Matrix([gl(r,sr,3) for r in rows])
assert cancel(v3[xs.index(L)])==0
g17=H[17]
assert cancel(gl(g17,sr,3)+(Matrix([[at(g17.diff(y)).subs(c0,simultaneous=True) for y in xs]])*v3)[0])==0
print('MF727_AUNIT_3OVER8_GENERIC_DELTA_CONE_CERTIFIED',flush=True)
print('MF725_AUNIT_3OVER8_FREEZE_ZERO_LAMBDA_CUBIC',factor(v3[xs.index(L)]),flush=True)
for k,r in [(17,H[17]),(11,lo[11]),(3,lo[3]),(5,lo[5]),(9,lo[9])]:
 d=Matrix([[at(r.diff(y)).subs(c0,simultaneous=True) for y in xs]])
 print('MF725_AUNIT_3OVER8_FREEZE_ZERO_CUBIC',k,factor(gl(r,sr,3)+(d*v3)[0]),flush=True)
s0={F:0,G:0,D:3*U/8,K:U*P/4,J:U*R/8,V:U*A/8,L:0}
for core in [H[17],H[19],H[23],H[15]-U*H[18]/2,lo[5],lo[9],lo[11],lo[7]-U*lo[10]/4]:
 assert cancel(core.subs(s0,simultaneous=True))==0
rest=[r.subs(s0,simultaneous=True) for r in [lo[6],lo[10],H[18]]]
pt={P:0,q:0,R:0,I:0,t:0}
units=Matrix([[cancel(r.diff(v).subs(pt,simultaneous=True)) for v in (R,I,t)] for r in rest])
for r in rest: assert cancel(r.subs(pt,simultaneous=True))==0
assert cancel(units.det()+36*A**2*B**2)==0
print('MF733_EXACT_UNFORCED_A_UNIT_FAMILY',factor(units.det()),flush=True)
