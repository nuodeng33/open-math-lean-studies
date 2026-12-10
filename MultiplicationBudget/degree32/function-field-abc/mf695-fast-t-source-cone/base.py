import pickle
from sympy import symbols,Poly,expand,factor,Matrix
from fractions import Fraction as C
x,A,R,P,I,U,B=symbols('x A RR PP II U B')
def p(z):return Poly(z,x)
D=p(x**12+P*x**8+R*x**4+B)
Q0,Z0=p(x**32).div(D)
E=p(x**10+A*x**6+I*x**2)
O=p(U*(C(3,8)*x**9+P*x**5/4+R*x/8))
V=p(U*(x**7/4+A*x**3/8))
Qo,Zo=(p(U*x**29)-O*Q0).div(D)
Qe,Ze=(-E*Q0).div(D)
Z=(-O*Qe-E*Qo-V*Q0).rem(D)
lo={5:Zo.nth(5)-U*Z0.nth(8)/4,6:Ze.nth(6)+2*Z0.nth(8),3:Z.nth(3)+U*Z0.nth(8)/4,11:Z.nth(11),7:Z.nth(7),9:Zo.nth(9),10:Ze.nth(10)}
assert all(expand(lo[n])==0 for n in (5,9,11))
assert expand(lo[3]-U*lo[6]/8)==0
assert expand(lo[7]-U*lo[10]/4)==0
A,R,P,K,I,J,V,D,W,S,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
H,_,_,_,ys=pickle.load(open('mf808-fast-t-high-frozen.pkl','rb'))
s={z:0 for n,z in ys.items() if n!=3};s.update({D:0,V:0,L:0,K0:0,K:P*U/4,J:R*U/8})
assert all(expand(H[n].subs(s,simultaneous=True))==0 for n in (17,19,23))
assert expand((H[15]-U*H[18]/2).subs(s,simultaneous=True))==0
aa=H[18].subs(s,simultaneous=True)
M=Matrix([[expand(f.diff(v).subs({R:0,P:0,I:0,A:0,S:0,W:0},simultaneous=True)) for v in (A,I)] for f in (aa,lo[10])])
print('exact unforced fast t 2x2 pivot',M.det(),flush=True)
assert expand(M.det()-6*B)==0
print('unforced L11 and L5 identically vanish after full fast t Hensel',flush=True)
