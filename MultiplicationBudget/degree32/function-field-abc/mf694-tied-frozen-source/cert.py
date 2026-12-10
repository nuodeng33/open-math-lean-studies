import pickle
from sympy import symbols,expand,Matrix,factor
A,R,P,K,I,J,V,D,W,S,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
H,C,Hlin,vs,ys=pickle.load(open('fast-q-exact-high.pkl','rb'))
lo=pickle.load(open('mf807-tied-low-frozen.pkl','rb'))
F,G=ys[2],ys[5];cut={z:0 for n,z in ys.items() if n!=3}
z0={**cut,P:0,W:0,R:0,I:0,A:3*S/64,K:0,J:0,V:0,D:0,L:0,K0:0}
unk=(A,R,K,I,J,V,D,L)
cols=(F,G)
def v0(f):return expand(f.subs(z0,simultaneous=True))
rows=[H[n] for n in (17,18,19)]+[lo[n] for n in (5,6,3,7,10)]
assert all(not v0(f) for f in rows)
JA=Matrix([[v0(f.diff(u)) for u in unk] for f in rows])
JE=Matrix([[v0(f.diff(u)) for u in cols] for f in rows])
assert expand(JA.det()+884736*B**5*U)==0
print('nominal Jacobian',factor(JA.det()),flush=True)
delta=-JA.inv()*JE
for name,pol in [('H23',H[23]),('H15',H[15]),('R11',lo[11]),('R9',lo[9])]:
 W1=Matrix([[v0(pol.diff(u)) for u in unk]])*delta+Matrix([[v0(pol.diff(u)) for u in cols]])
 if name=='H23':assert [factor(t) for t in W1]==[7*U/12, -__import__('sympy').Rational(2,3)]
 print(name,'first true freeze coefficients',[factor(t) for t in W1],flush=True)

Ltrue=pickle.load(open('fast-q-exact-low.pkl','rb'))
unforced={**cut,D:0,V:0,L:0,K0:0,K:P*U/4,J:R*U/8}
aux=[Ltrue[6],Ltrue[10],expand(H[18].subs(unforced,simultaneous=True))]
assert all(not v0(f) for f in aux)
assert expand(Matrix([[v0(f.diff(v)) for v in (R,I,A)] for f in aux]).det()-768*B**2)==0
print('TIED_EARLY_EVEN_B_FROZEN_SOURCE_NONZERO',flush=True)
