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
rows=eqs+[lo[11]]
unk=xs+(q,)
M8=Matrix([[at(r.diff(v)) for v in unk] for r in rows])
M8i=M8.inv(method='DM')
t1=-M8i*Matrix([at(r.diff(P)) for r in rows])
print('MF722_EXACT_AXIS_FIRST',tuple(map(factor,t1)),flush=True)
eps=symbols('ax')
def grad(t):return Matrix([[at(t.diff(v)) for v in unk]])
def germ(f,ts,k):
  sub={P:eps,**{v:R0[v]+sum(eps**(j+1)*t[i] for j,t in enumerate(ts)) for i,v in enumerate(unk)}}
  return factor(expand(f.subs(sub,simultaneous=True)).coeff(eps,k))
u1=list(map(factor,t1))
t2=-M8i*Matrix([germ(f,[u1],2) for f in rows])
u2=list(map(factor,t2))
mix=lo[3]+5*B*H[17]
for name,row in [('h17',H[17]),('mix',mix),('l5',lo[5]),('l9',lo[9])]:
  g=grad(row)
  v=factor(germ(row,[u1],2)+(g*t2)[0])
  print('MF722_EXACT_AXIS_Q2',name,v,flush=True)
  if name=="mix":assert v==0
  if name=="h17":ref=v
  if name=="l5":assert cancel(v-B*ref)==0
t3=-M8i*Matrix([germ(f,[u1,u2],3) for f in rows])
for name,row in [('h17',H[17]),('mix',mix),('l5',lo[5]),('l9',lo[9])]:
  g=grad(row)
  v=factor(germ(row,[u1,u2],3)+(g*t3)[0])
  print('MF722_EXACT_AXIS_Q3',name,v,flush=True)
  if name=="mix":assert v==0
  if name=="h17":ref=v
  if name=="l5":assert cancel(v-B*ref)==0
assert all(at(r)==0 for r in rows+[mix])
assert cancel(t1[-1])==0
assert cancel(germ(mix,[u1],1))==0
assert cancel(t2[xs.index(L)].subs({D:2*U/5,F:0,G:0,Z:0},simultaneous=True)+1/A)==0
res0={D:2*U/5,F:0,G:0,Z:0}
assert cancel(M8.det().subs(res0,simultaneous=True))!=0
print('MF723_EXACT_FREEZE_COMBINATION_IN_P4',flush=True)

assert cancel(germ(lo[5]-B*H[17],[u1],1))==0
print('MF748_EXACT_EARLY_C5_THROUGH_P3',flush=True)
