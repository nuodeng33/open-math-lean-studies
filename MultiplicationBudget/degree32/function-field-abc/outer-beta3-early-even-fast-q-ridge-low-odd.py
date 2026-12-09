"""R5 and R11 close the remaining strong-q ridge by monic division."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-q-ridge-low-even.py').read_text())
x0,p1,r1,b1,a1,l1,i1,U1,z1,J1=symbols('x p1 r1 b1 a1 l1 i1 U1 z1 J1')
def P0(expr):
    return Poly(expr,x0)
Dv=P0(x0**12+p1*x0**8+r1*x0**4+b1)
Ev=P0(a1*x0**10+l1*x0**6+i1*x0**2)
Hv=P0(U1*(3*x0**9+2*p1*x0**5+r1*x0)/8)
Tv=P0(U1*(2*a1*x0**7+l1*x0**3)/8)
Q0,R0=divmod(P0(x0**32),Dv)
Q1,R1=divmod(-Ev*Q0,Dv)
OH,OR=divmod(P0(U1*x0**29)-Hv*Q0,Dv)
assert expand(OR.nth(5)-U1*R0.nth(8)/4)==0
assert expand((-Ev*OH-Hv*Q1-Tv*Q0).rem(Dv).nth(11))==0
J0row=(-P0(J1*x0/8)*Q0).rem(Dv).nth(5)
assert expand(J0row+(J1/8)*(4*b1*p1+p1**4-6*p1**2*r1+3*r1**2))==0
s1={p1:0,r1:-3*z1*z1,b1:-Q(9,2)*z1**3,a1:0,i1:-3*z1*l1}
Dv,Ev,Hv,Tv=[P0(ZZ.as_expr().subs(s1)) for ZZ in (Dv,Ev,Hv,Tv)]
EQQ,ERR=[],[]
Src=P0(x0**32)
for j3 in range(4):
    XQ,XR=divmod(Src,Dv)
    EQQ.append(XQ)
    ERR.append(XR)
    Src=-Ev*XQ
Qodd=P0(0)
for j3 in range(4):
    Src=(P0(U1*x0**29)-Hv*EQQ[0]) if j3==0 else -Ev*Qodd-Hv*EQQ[j3]-Tv*EQQ[j3-1]
    if j3>=2:
        Src-=P0(J1*x0/8)*EQQ[j3-2]
    Qodd,Rodd=divmod(Src,Dv)
    if j3==2:
        R5c=expand(Rodd.nth(5)-U1*ERR[j3].nth(8)/4)
    if j3==3:
        R11c=expand(Rodd.nth(11))
Js=Q(3,2)*U1*l1*l1/z1
assert expand(R5c- (Q(81,16)*U1*l1*l1*z1**3-Q(27,8)*J1*z1**4))==0
assert expand(R5c.subs(J1,Js))==0
assert expand(R11c.subs(J1,Js)+U1*l1**3)==0
print('232: exact low R5 fixes J; original R11 leaves the nonzero cubic -U*l^3.')
