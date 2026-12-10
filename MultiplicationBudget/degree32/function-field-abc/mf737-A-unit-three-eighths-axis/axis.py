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
p0=-mi*Matrix([at(r.diff(P)) for r in rows])
p1=list(map(factor,p0))
def ev(row,js,n):
    args={P:eps,q:0}
    args.update({v:R0[v]+sum(p[i]*eps**(k+1) for k,p in enumerate(js)) for i,v in enumerate(unk)})
    return factor(expand(row.subs(args,simultaneous=True)).coeff(eps,n))
r2=-mi*Matrix([ev(r,[p1],2) for r in rows])
js2=list(map(factor,r2))
def read(row,rs,seq,n):
 return factor(ev(row,rs,n)+(Matrix([[at(row.diff(v)) for v in unk]])*seq)[0])
J2=read(H[17],[p1],r2,2)
L2=factor(r2[unk.index(L)])
print('MF737_AXIS_EXACT_QUAD',J2,L2,flush=True)
r3=-mi*Matrix([ev(r,[p1,js2],3) for r in rows])
J3=read(H[17],[p1,js2],r3,3).subs(D,baseD,simultaneous=True)
L3=factor(r3[unk.index(L)].subs(D,baseD,simultaneous=True))
Dshift=factor(-J3/J2.diff(D).subs(D,baseD,simultaneous=True))
Lafter=factor(L3+L2.diff(D).subs(D,baseD,simultaneous=True)*Dshift)
print('MF737_REEXACT_CENTER_SHIFT',Dshift,flush=True)
print('MF737_AXIS_LAMBDA_CUBIC_AFTER_H17',Lafter,flush=True)
for name,r in [('l11',lo[11]),('l3',lo[3]),('l5',lo[5]),('l9',lo[9])]:
 j2=read(r,[p1],r2,2)
 j3=read(r,[p1,js2],r3,3).subs(D,baseD,simultaneous=True)
 rr=factor(j3+j2.diff(D).subs(D,baseD,simultaneous=True)*Dshift)
 print('MF737_AXIS_LOW_CUBIC_AFTER_H17',name,rr,flush=True)
assert cancel(Dshift+(7*F*U-8*G)/(144*A))==0
assert Lafter==0
j11=read(lo[11],[p1],r2,2)
assert cancel(j11.subs(D,baseD,simultaneous=True))==0
j11_after=cancel(read(lo[11],[p1,js2],r3,3).subs(D,baseD,simultaneous=True)+j11.diff(D).subs(D,baseD,simultaneous=True)*Dshift)
assert j11_after==0
print('MF737_EXACT_AXIS_CUBIC_CANCELLATION_CERTIFIED',flush=True)
