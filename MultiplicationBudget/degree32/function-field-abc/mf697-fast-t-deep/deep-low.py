from sympy import Poly,symbols,expand,factor,Matrix,solve
from fractions import Fraction as C
x,A,R,P,I,U,B,F,G,Z,K,J,V,H=symbols('x A RR PP II U B F G Z KK11 JJ VV H')
def p(z):return Poly(z,x)
D=p(x**12+P*x**8+R*x**4+B)
Q0,Z0=p(x**32).div(D)
E=p(x**10+A*x**6+I*x**2)
O=p(H*x**9+K*x**5+J*x)
u=G/3-2*H+F*H+U-2*F*U/3
T=p(u*x**7+(V+U*A/8)*x**3)
Qo,Zo=(p(U*x**29)-O*Q0).div(D)
Qe,Ze=(p(F*x**30)-E*Q0).div(D)
Rmix=(p(G*x**27)-O*Qe-E*Qo-T*Q0).rem(D)
c3=4*F*U/3-4*F*H+G/3-4*U+10*H
Lo={5:Zo.nth(5)-(U-2*H)*Z0.nth(8),6:Ze.nth(6)-(F-2)*Z0.nth(8),3:Rmix.nth(3)-c3*Z0.nth(8),11:Rmix.nth(11),7:Rmix.nth(7),9:Zo.nth(9),10:Ze.nth(10)}
delta=-(7*F*U-8*G)/(120*(3*F-8));H0=3*U/8+delta
A0=(F-2)*P;K0=P*(U/4-2*delta)
V0= -P*(96*delta*F-240*delta+7*F*U-8*G)/24
S={A:A0,K:K0,V:V0,H:H0}
Y={j:factor(z.subs(S,simultaneous=True)) for j,z in Lo.items()}
for j,z in Y.items(): print('fast-t on S=0',j,'input counts',len(expand(z).as_ordered_terms()),'leading origin',factor(z.subs({P:0,R:0,I:0,J:0,F:0,G:0})),flush=True)



from sympy import cancel
Q=symbols('shiftJ')
b0=B+2*P**3-3*P*R
i0=-Y[10].subs(I,0)/(2*b0);j0=-Y[9].subs(J,0)/(2*b0)
rep={I:i0+Z*Q,J:j0+Q}

from sympy import Poly,together
Y["diff"]=factor(Y[3]-U*Y[6]/8)
def substituted(n):
 row=Poly(Y[n],I,J)
 q0=[0,0,0]
 for (i,j),c in row.terms():
  for (a,),t in Poly(((i0+Z*Q)**i*(j0+Q)**j),Q).terms():q0[a]+=c*t
 return [factor(c) for c in q0]
D0=7*F*U-8*G
a7=substituted(7); a11=substituted(11)
assert cancel(a7[0]+P**5*(2*B-P*R)*D0*(3*B+2*P**3-4*P*R)/(15*b0**2))==0
assert cancel(a7[1].subs({F:0,G:0,Z:0,P:0,R:0},simultaneous=True)+4*B)==0
assert cancel(a7[2]+4*P*Z)==0
assert cancel(a11[0]+P**4*D0*(5*B**2+20*B*P**3-30*B*P*R+4*P**6-20*P**4*R+20*P**2*R**2)/(30*b0**2))==0
assert cancel(a11[2]-2*Z)==0
for n in (6,"diff"):
 cs=substituted(n)
 num,den=cs[0].as_numer_denom()
 J0=Poly(num,P,R)
 assert min(a+b for (a,b),v in J0.terms())==3
 d0=den.subs({P:0,R:0},simultaneous=True)
 gi=sum(v*P**a*R**b for (a,b),v in J0.terms() if a+b==3)
 g0=cancel(gi/d0)
 if n==6:assert expand(g0.subs({F:0,G:0,Z:0},simultaneous=True)-8*(5*B*P**3-R**3))==0
 else:
  assert cancel(cs[0].subs({F:0,G:0,Z:0},simultaneous=True))==0
  e=symbols('ee')
  lead=g0.subs({F:F*e,G:G*e,Z:Z*e},simultaneous=True).series(e,0,2).removeO().expand().coeff(e,1)
  assert expand(lead+(25*B*P**3+3*R**3)*D0/60)==0
 print("row",n,"S=0 minimum geometric degree 3 verified",flush=True)
print('FAST_T_BLAT_DEEP_LOW_OBSTRUCTION_CERTIFIED',flush=True)
