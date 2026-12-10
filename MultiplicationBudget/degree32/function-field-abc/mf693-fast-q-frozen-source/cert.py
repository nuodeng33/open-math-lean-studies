import pickle
from sympy import symbols,expand,Matrix
A,R,P,K,I,J,V,D,W,S,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
H,C,Hlin,vs,ys=pickle.load(open('fast-q-exact-high.pkl','rb'))
lo=pickle.load(open('fast-q-exact-low.pkl','rb'))
L0={z:0 for n,z in ys.items() if n not in (2,3,5)}
F,G=ys[2],ys[5]
assert expand(C[23].subs(L0,simultaneous=True)-(7*F*U/12-2*G/3))==0
all_frozen={z:0 for n,z in ys.items() if n!=3}
assert not expand(Hlin[23].subs(all_frozen,simultaneous=True))
base={**all_frozen,D:0,V:0,L:0,K0:0,K:P*U/4,J:R*U/8}
for n in (17,23,19):
 assert not expand(H[n].subs(base,simultaneous=True))
assert not expand((H[15]-U*H[18]/2).subs(base,simultaneous=True))
F0=[lo[6],lo[10],expand(H[18].subs(base,simultaneous=True))]
vs0=(R,I,A)
z0={x:0 for x in (R,I,A,P,W,S)}
assert all(not expand(f.subs(z0,simultaneous=True)) for f in F0)
d0=Matrix([[f.diff(x).subs(z0,simultaneous=True) for x in vs0] for f in F0]).det()
assert expand(d0-768*B**2)==0
print('EXACT_FAST_Q_BASE_AND_FROZEN_SOURCE',d0,flush=True)

actual_low=pickle.load(open('fast-q-exact-low-jac.pkl','rb'))
rows=[Hlin[n] for n in (17,18,19)]+[actual_low[n] for n in (5,6,3,7,10)]
base0={**all_frozen,K0:0}
J0=Matrix([[expand(f.subs(base0,simultaneous=True).diff(x)) for x in (A,R,K,I,J,V,D,L)] for f in rows]).det()
assert expand(J0+884736*B**5*U)==0
print('FAST_Q_UNFORCED_FAMILY_AND_ACTUAL_JACOBIANS',d0,J0,flush=True)
