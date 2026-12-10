from sympy import Poly,symbols,expand,factor,Matrix,cancel
x,R,I,J,U,B,F,G,Z,H=symbols('x RR II JJ U B F G Z DD')
def p(z):return Poly(z,x)
D0=p(x**12+R*x**4+B)
Q0,Z0=p(x**32).div(D0)
E=p(x**10+I*x**2)
O=p(H*x**9+J*x)
u=G/3-2*H+F*H+U-2*F*U/3
T=p(u*x**7)
Qo,Zo=(p(U*x**29)-O*Q0).div(D0)
Qe,Ze=(p(F*x**30)-E*Q0).div(D0)
Rmix=(p(G*x**27)-O*Qe-E*Qo-T*Q0).rem(D0)
c3=4*F*U/3-4*F*H+G/3-4*U+10*H
lo={5:Zo.nth(5)-(U-2*H)*Z0.nth(8),6:Ze.nth(6)-(F-2)*Z0.nth(8),3:Rmix.nth(3)-c3*Z0.nth(8),11:Rmix.nth(11),7:Rmix.nth(7),9:Zo.nth(9),10:Ze.nth(10)}
C=[lo[7],lo[10]-Z*lo[9]]
print('P=q=0 raw low7/feedback',list(map(factor,C)),flush=True)
M=Matrix([[expand(z).diff(v) for v in (I,J)] for z in C])
assert all(not t.has(I,J) for t in M)
print('Jacobian',factor(M.det()),flush=True)
sol=-M.inv()*Matrix([z.subs({I:0,J:0},simultaneous=True) for z in C])
for n in (5,6,3,11,9):print(n,factor(lo[n].subs({I:sol[0],J:sol[1]},simultaneous=True)),flush=True)

assert cancel(lo[11].subs({I:sol[0],J:sol[1]},simultaneous=True))==0
assert expand(M.det().subs({F:0,Z:0},simultaneous=True)-8*B**2)==0
