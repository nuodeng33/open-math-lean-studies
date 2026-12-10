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
poles=eqs+[lo[11]]
vv=xs+(q,)
zz={D:2*U/5,F:0,G:0,Z:0}
fbase={**R0,**zz,V:A*U/5}
Hh=[r.subs(zz,simultaneous=True) for r in poles]
origin=lambda z:cancel(z.subs(fbase,simultaneous=True))
M8=Matrix([[origin(r.diff(v)) for v in vv] for r in Hh])
print('MF716_TWO_FIFTHS_PIVOT_WITH_Q',factor(M8.det()),flush=True)
Mi=M8.inv(method='DM')
aa=symbols('aa')
zero=[0]*len(vv)
seq=[zero]*5
def jj(r,n):
    args={P:aa,**{v:fbase[v]+sum(seq[k][i]*aa**k for k in range(1,n)) for i,v in enumerate(vv)}}
    z=r.subs(args,simultaneous=True)
    return factor(z.series(aa,0,n+1).removeO().expand().coeff(aa,n))
hrest=[H[17],lo[3],lo[3]+5*B*H[17],lo[5],lo[9]]
for n in range(1,5):
    v=list(map(factor,-Mi*Matrix([jj(r,n) for r in Hh])))
    for name,r in zip(('h17','l3','combo','l5','l9'),hrest):
       rr=r.subs(zz,simultaneous=True)
       a=factor(jj(rr,n)+sum(origin(rr.diff(t0))*y for t0,y in zip(vv,v)))
       print('MF716_PURE_AXIS',n,name,a,flush=True)
       if name=="combo":assert cancel(a-(189*A**2*U/20 if n==4 else 0))==0
    print('MF716_PURE_AXIS_UNKNOWN',n,v,flush=True)
    seq[n]=v
print('MF723_AUNIT_PURE_QUARTIC_CERTIFIED',flush=True)
