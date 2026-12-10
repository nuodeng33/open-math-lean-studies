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
zero={A:0,V:(3-F)*K,t:0,I:0,J:0,R:0,P:0,q:0,L:0}
freeze={F:0,G:0,Z:0}
unknown=(A,V,t,I,J,R)
pars=(P,q,L)
def at(r):return cancel(r.subs(zero,simultaneous=True))
piv=[H[19],H[23],H[17],lo[7],lo[10]-Z*lo[9],lo[5]]
assert all(at(r)==0 for r in piv+[H[15],lo[11]])
M=Matrix([[at(r.diff(u)) for u in unknown] for r in piv])
M0=M.subs(freeze,simultaneous=True)
print('KUNIT_COMPLETE_BASE_DET',factor(M0.det()),flush=True)
direct=Matrix([[at(r.diff(u)) for u in pars] for r in piv])
for r in [H[17],H[15]]:
    print('KUNIT_ARBITRARY_FREEZE_RAW_LINEAR',tuple((str(x),factor(at(r.diff(x)))) for x in (*unknown,*pars)),flush=True)
    assert all(at(r.diff(x))==0 for x in (*unknown,*pars) if x!=t)
Mi=M0.inv(method='DM')
first=list(map(factor,-Mi*direct.subs(freeze,simultaneous=True)*Matrix(pars)))
ee=symbols('ee')
sh={**{p:ee*p for p in pars},**{u:zero[u].subs(freeze,simultaneous=True)+ee*w if hasattr(zero[u],'subs') else ee*w for u,w in zip(unknown,first)}}
def jet(r,n):return factor(expand(r.subs(freeze,simultaneous=True).subs(sh,simultaneous=True)).coeff(ee,n))
seq=list(map(factor,-Mi*Matrix([jet(r,2) for r in piv])))
v11=jet(lo[11],1)
r15=factor(jet(H[15],2)+sum(at(H[15].diff(x)).subs(freeze,simultaneous=True)*d for x,d in zip(unknown,seq)))
assert cancel(v11-10*B*q*(8*D-3*U))==0
assert cancel(r15+4*K*(3*L**2+50*L*(P-q)-10*(3*(P-q)**2+q**2)))==0
print('KUNIT_COMPLETE_QUADRATIC',v11,r15,flush=True)
Ho,_,_,_,_=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
un=lambda j:expand(t*Ho[j].subs(W,0)+Ho[j].diff(W))
full=un(15)-(4-F)*un(17)
outside=expand(full.subs(zero,simultaneous=True))
w={z:n-(3 if n%4==3 else 2 if n%4==2 else 5 if n%4==1 else 0) for n,z in ys.items() if n not in (2,3,5)}
w[K0]=4
print('KUNIT_OUTSIDE_LATE',factor(outside),flush=True)
print('KUNIT_OUTSIDE_LATE_WEIGHTS',[(p,sum(a*b for a,b in zip(p,w.values())),str(c)[:160]) for p,c in Poly(outside,*w).terms() if c],flush=True)
assert cancel(M0.det()-1728*B**3*K**3)==0
directk=3*(U-4*D)*K**2*K0
for mon,c in Poly(expand(outside-directk),*w).terms():
    assert not c or sum(a*b for a,b in zip(mon,w.values()))>=8
from sympy import discriminant
assert discriminant(3*L**2+50*L*P-30*P**2,L)==2860*P**2
print('MF717_KUNIT_ANISOTROPY_AND_PURE_KAPPA',directk,flush=True)
