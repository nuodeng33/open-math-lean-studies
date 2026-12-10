from sympy import Poly,symbols,expand,factor
from fractions import Fraction as Q
x,A,R,P,I,U,B=symbols('x A RR PP II U B')
def p(z):return Poly(z,x)
D=p(x**12+P*x**8+R*x**4+B)
Q0,Z0=p(x**32).div(D)
E=p(A*x**10+x**6+I*x**2)
O=p(U*(Q(3,8)*x**9+P*x**5/4+R*x/8))
V=p(U*(A*x**7/4+x**3/8))
Qo,Zo=(p(U*x**29)-O*Q0).div(D)
Qe,Ze=(-E*Q0).div(D)
Z=(-O*Qe-E*Qo-V*Q0).rem(D)
lo={5:Zo.nth(5)-U*Z0.nth(8)/4,6:Ze.nth(6)+2*A*Z0.nth(8),3:Z.nth(3)+A*U*Z0.nth(8)/4,11:Z.nth(11),7:Z.nth(7),9:Zo.nth(9),10:Ze.nth(10)}
for n,z in lo.items():print(n,factor(z),flush=True)

assert all(expand(lo[n])==0 for n in (5,9,11))
assert expand(lo[3]-U*lo[6]/8)==0
assert expand(lo[7]-U*lo[10]/4)==0
import pickle
with open('fast-q-exact-low.pkl','wb') as f:pickle.dump(lo,f)
