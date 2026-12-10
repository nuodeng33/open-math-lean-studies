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
rows=eqs
unk=xs
baseD=3*U/8
eps=symbols('g')
M8=M
mi=M8.inv(method='DM')
C=lo[3]+5*B*H[17]
gradC=Matrix([[at(C.diff(x)) for x in xs]])
grad11=Matrix([[at(lo[11].diff(x)) for x in xs]])
for x in (P,q):
 move=-mi*Matrix([at(r.diff(x)) for r in rows])
 assert cancel(at(C.diff(x))+(gradC*move)[0])==0
 coeff=cancel(at(lo[11].diff(x))+(grad11*move)[0])
 expected=0 if x==P else -2*B*(45*D*F-120*D-16*F*U-G+45*U)/3
 print('MF764_FULL_L11_LINEAR',x,factor(coeff),flush=True)
 assert cancel(coeff-expected)==0
s0={F:0,G:0,D:3*U/8,K:U*P/4,J:U*R/8,V:U*A/8,L:0}
assert cancel((lo[3]-U*lo[6]/8).subs(s0,simultaneous=True))==0
assert cancel(C.subs(s0,simultaneous=True)-U*lo[6].subs(s0,simultaneous=True)/8)==0
print('MF764_FULL_C_EXACT_BASE_AND_LINEAR_OK',flush=True)
assert at(C)==0
print('MF766_EXACT_ARBITRARY_D_ZERO_GEOMETRY_C',flush=True)
