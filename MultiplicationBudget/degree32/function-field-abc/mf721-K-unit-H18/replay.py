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
# Freeze-order independent grading: P,q,lambda degree 1, kappa degree 2.
raw,_,_,_,_=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
H0={n:expand(p.subs({z:0 for z in late if z!=K0},simultaneous=True)) for n,p in raw.items()}
for n in (17,18,15):
 H0[n]=expand(t*H0[n].subs(W,0)+H0[n].diff(W))
orig={A:0,V:(3-F)*K,t:0,I:0,J:0,R:0,P:0,q:0,L:0,K0:0}
unknown=(A,V,t,I,J,R)
pars=(P,q,L)
rows=[H0[19],H0[23],H0[17],lo[7],lo[10]-Z*lo[9],lo[5]]
at=lambda p:cancel(p.subs(orig,simultaneous=True))
M=Matrix([[at(r.diff(v)) for v in unknown] for r in rows])
s0={F:0,G:0,Z:0}
M0=M.subs(s0,simultaneous=True)
Q=Matrix([[at(r.diff(v)) for v in pars] for r in rows])
mi=M.inv(method='DM')
r1=-mi*Q*Matrix(pars)
sec=symbols('g')
def tr(f,ws,n,fs):
    js={**{p:sec*p for p in pars},K0:sec**2*K0}
    js.update({x:orig[x].subs(fs,simultaneous=True)+sum(z[j]*sec**(k+1) for k,z in enumerate(ws)) if hasattr(orig[x],'subs') else sum(z[j]*sec**(k+1) for k,z in enumerate(ws)) for j,x in enumerate(unknown)})
    return factor(expand(f.subs(fs,simultaneous=True).subs(js,simultaneous=True)).coeff(sec,n))
grad18=Matrix([[at(H0[18].diff(v)) for v in unknown]])
src2=Matrix([tr(r,[list(r1)],2,{}) for r in rows])
r2=-mi*src2
kg=cancel(tr(H0[18],[list(r1)],2,{})+(grad18*r2)[0])
print('MF720_KUNIT_H18_QUADRATIC_WITH_ARBITRARY_FREEZE_AND_KAPPA',factor(kg),flush=True)
assert cancel(kg+3*K0*K**2)==0
assert all(at(H0[18].diff(v))==0 for v in (*unknown,*pars))
H18full=expand(t*raw[18].subs(W,0)+raw[18].diff(W))
outside=expand(H18full.subs({x:y for x,y in orig.items() if x!=K0},simultaneous=True)+3*K0*K**2)
w={z:n-(3 if n%4==3 else 2 if n%4==2 else 5 if n%4==1 else 0) for n,z in ys.items() if n not in (2,3,5)}
w[K0]=4
for mon,c in Poly(outside,*w).terms():
    assert not c or sum(a*b for a,b in zip(mon,w.values()))>=8,(mon,c)
print('MF721_KUNIT_H18_PURE_KAPPA_AND_LATE_BOUND',factor(outside),flush=True)
