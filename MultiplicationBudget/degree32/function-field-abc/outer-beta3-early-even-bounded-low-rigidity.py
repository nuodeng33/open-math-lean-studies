"""Original low rows force the same bounded profile through both pivot losses."""
from pathlib import Path
from sympy import Rational as Q, solve, cancel, resultant, linear_eq_to_matrix
src=Path(__file__).with_name('outer-beta3-early-even-p0-fast-t.py').read_text()
exec(src[:src.index('S={p:0')])
LL={j:expr(lo[j]).subs({A:0,p:0,F:0}) for j in (3,5,6,7,9,11,'prefix')}
rr10=expr(R10).subs({p:0,A:0})
LL[9]=expand(LL[9]+V['nu']*rr10)
assert expand(LL['prefix']-3*(u-a*(U-2*h)))==0
assert LL[7].coeff(v)==-3*r**2
R7=LL[7].subs(u,a*(U-2*h))
VV=solve(R7,v)[0]
L3=LL[3].subs(u,a*(U-2*h)).subs(v,VV)
L11=LL[11].subs(u,a*(U-2*h)).subs(v,VV)
D=4*b**2+3*r**3
W=12*b**2+r**3
L=U*r-8*J0
assert expand(linear_eq_to_matrix([LL[6],rr10],[l,i])[0].det()+3*r*D)==0
assert expand(linear_eq_to_matrix([LL[5],LL[9]],[h,k])[0].det()+3*r**2*W)==0
ev=solve([LL[6],rr10],[l,i])
od=solve([LL[5],LL[9]],[h,k])
def rep(f,ss):
    return f.subs(ss,simultaneous=True)
N3=-560*b**4+312*b**2*r**3+117*r**6
N11=40*b**4+9*r**6
assert cancel(rep(rep(L3,ev),od)+a*r**2*L*N3/(9*D*W))==0
assert cancel(rep(rep(L11,ev),od)+16*a*r*L*N11/(9*D*W))==0
assert resultant(N3,N11,b)==16776010654617600*r**24

z=symbols('z')
# D=0, r nonzero: b nonzero, eliminate i and force a=0.
i0=solve(LL[6],i)[0]
assert cancel(rr10.subs(i,i0)+16*a*b*r/3+l*D/r)==0
se={r:-3*z**2,b:-Q(9,2)*z**3}
assert cancel(rep(rep(L11.subs(i,i0).subs(a,0),od),se)
              +Q(21,8)*l*z*(8*J0+3*U*z**2))==0

# W=0: R5/R9 compatibility forces U*r=8*J0 before solving for k.
ho=solve(LL[5],h)[0]
assert cancel(LL[9].subs(h,ho)-2*b*L+3*W*k/r)==0
so={r:-12*z**2,b:-12*z**3}
assert cancel(rep(rep(L11.subs(h,ho),ev).subs(J0,U*r/8),so)+1336*a*k*z**3)==0
baseline={h:3*U/8,k:0,J0:U*r/8}
assert cancel(rep(VV,baseline)-U*l/8-U*rr10/(12*r**2))==0
def high(j):
    return expand(sum(c.subs(p,0)*q**x*t**y for (n,(x,y)),c in out.items() if n==j))
for j in (17,19,23):
    assert expand(high(j).subs({**baseline,v:U*l/8}))==0
HH=high(15).subs({**baseline,v:U*l/8})
Dt=48*b**2*q**3-20*b*q**2*r**2+3*b*r**2*t+36*q**3*r**3-3*q*r**4
assert cancel(rep(HH,ev)+8*U*a*Dt/(3*D))==0
assert cancel(HH.subs({a:0,i:-2*b*l/r})+U*l*(-4*b*q+20*q**2*r-3*r*t)/(2*r))==0
print('245: the bounded early-even original low rows force r U=8 J0 and the universal odd baseline, including both rank losses.')
