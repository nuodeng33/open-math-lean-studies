import pickle
from sympy import symbols, expand, factor, Poly, Matrix, cancel
A,R,P,K,I,J,V,D,W,S,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
H,_,_,_,ys=pickle.load(open('mf808-fast-t-high-frozen.pkl','rb'))
_,Lo=pickle.load(open('mf810-fast-t-low4-frozen.pkl','rb'))
F,G=ys[2],ys[5]; Z=symbols('tilt_inverse')
s={x:0 for n,x in ys.items() if n not in (2,3,5)}
s.update({S:0,L:0,K0:0})
v0=-P*(96*D*F-240*D+7*F*U-8*G)/24
d0=-(7*F*U-8*G)/(120*(3*F-8))
u0={A:(F-2)*P,K:P*(U/4-2*D),V:v0}
for n in H:
 assert factor(H[n].subs(s,simultaneous=True).subs(u0,simultaneous=True).subs(D,d0))==0,n
print('S=0 exact five high rows allow lambda identically zero',flush=True)
o={x:0 for x in (A,R,P,K,I,J,V,D,S,L,K0,F,G,Z)}
o.update({z:0 for j,z in ys.items() if j!=3})
M=Matrix([[expand(x.diff(u).subs(o,simultaneous=True)) for u in (I,J)] for x in (Lo[7],Lo[10]-Z*Lo[9])])
print('S=0 remaining low pair Jacobian',factor(M.det()),flush=True)
assert expand(M.det()-8*B**2)==0
