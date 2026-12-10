from sympy import *
x,b,r,h,k= symbols('x b r h k')
P=lambda f: Poly(f,x)
D=P(x**12+r*x**4+b);O=P(h*x**9+k*x**5)
Q0=P(x**32).div(D)[0];Q1=(-O*Q0).div(D)[0];R2=(-O*Q1).rem(D)
g=cancel(R2.nth(6).subs(h,6*b*k/r**2))
w=(12*b*b+r**3)
res=rem(g.as_numer_denom()[0],w,b)/g.as_numer_denom()[1]
print('507 R6 pure odd square',R2.nth(6),'W=0',factor(res))

assert expand(res-33*b*k**2)==0
