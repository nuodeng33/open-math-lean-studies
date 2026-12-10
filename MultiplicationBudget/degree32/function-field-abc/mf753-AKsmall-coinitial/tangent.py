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
zero={A:0,K:0,V:0,t:0,I:0,J:0,R:0,P:0,q:0,L:0,F:0,G:0,Z:0}
unknown=(V,I,J)
params=(A,K,R,P,q,L,t,F,G,Z)
at=lambda p:cancel(p.subs(zero,simultaneous=True))
rows=[H[23],lo[10]-Z*lo[9],lo[7]]
M=Matrix([[at(r.diff(v)) for v in unknown] for r in rows])
Mi=M.inv(method='DM')
print('MF749_AK_SMALL_PIVOT',factor(M.det()),flush=True)
v1=list(map(factor,-Mi*Matrix([sum(at(r.diff(p))*p for p in params) for r in rows])))
print('MF749_AK_SMALL_FIRST',v1,flush=True)
eps=symbols('ep')
mp={**{x:eps*x for x in params},**dict(zip(unknown,[eps*v for v in v1]))}
jet=lambda r,n:factor(expand(r.subs(mp,simultaneous=True)).coeff(eps,n))
v2=list(map(factor,-Mi*Matrix([jet(r,2) for r in rows])))
for n,r in [(17,H[17]),(18,H[18]),(19,H[19]),(15,H[15]),(5,lo[5]),(6,lo[6]),(3,lo[3]),(9,lo[9]),(11,lo[11])]:
 z=factor(jet(r,2)+sum(at(r.diff(v))*a for v,a in zip(unknown,v2)))
 print('MF749_AK_SMALL_RESIDUAL',n,'linear',jet(r,1),'quadratic',z,flush=True)
pvars=(A,K,R,P,q,L,t)
arbitrary={x:v for x,v in zero.items() if x not in (F,G,Z)}
bb=lambda r:cancel(r.subs(arbitrary,simultaneous=True))
mfull=Matrix([[bb(r.diff(v)) for v in unknown] for r in rows])
pfull=Matrix([[bb(r.diff(v)) for v in pvars] for r in rows])
fullfirst=-mfull.inv(method='DM')*pfull
q2={}
for n,r in [(17,H[17]),(18,H[18]),(19,H[19]),(15,H[15]),(5,lo[5]),(6,lo[6]),(3,lo[3]),(11,lo[11])]:
 assert bb(r)==0
 ren=Matrix([[bb(r.diff(v)) for v in pvars]])+Matrix([[bb(r.diff(v)) for v in unknown]])*fullfirst
 rr=list(map(factor,ren))
 if n!=11:assert all(r==0 for r in rr),(n,rr)
 else:
  assert all(r==0 for v,r in zip(pvars,rr) if v!=q)
  assert cancel(rr[pvars.index(q)].subs({F:0,G:0,Z:0},simultaneous=True)-10*B*(8*D-3*U))==0
 print('MF753_FULL_EARLY_LINEAR',n,rr,flush=True)
 q2[n]=factor(jet(r,2)+sum(at(r.diff(v))*a for v,a in zip(unknown,v2)))
a0=-(L+6*P)/3
k0=(3*D-U)*L+(U-2*D)*P
sk={q:0,A:a0,K:k0}
cond=5*(20*D-7*U)*L-15*(8*D-3*U)*P
assert cancel(q2[15].subs(sk,simultaneous=True)-t*cond)==0
assert cancel(q2[3].subs(sk,simultaneous=True)+2*B*R*cond)==0
T=1144*D**2-814*D*U+145*U**2
rhs=q2[19].subs(sk,simultaneous=True).subs(L,3*(8*D-3*U)*P/(20*D-7*U))
assert cancel(rhs+6*P**2*(8*D-3*U)*T/(20*D-7*U)**2)==0
assert cancel(q2[19].subs(sk,simultaneous=True).subs({D:7*U/20,P:0},simultaneous=True)-4*U*L**2/5)==0
from sympy import discriminant
assert discriminant(T,D)==-924*U**2
print('MF753_AK_SMALL_COINITIAL_REDUCES_TO_H19_DISCRIMINANT',factor(rhs),flush=True)
