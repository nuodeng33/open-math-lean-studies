"""Next-weight low/high feedback and its rank-deficient exceptions."""
from pathlib import Path
import os
base=Path(os.environ['MF25_SOURCE'])
here=Path(__file__).resolve()
exec(here.with_name('outer-beta3-early-even-bounded-tilt-rigidity.py').read_text())
from sympy import diff
t0=solve(Dt,t)[0]
def jac(f):
    return Matrix([[diff(F0,z0) for z0 in (h,k,J0)]
                   for F0 in (LL[5],high(17),f)]).det()
JJ11,JJ3=map(jac,(L11,L3))
assert cancel(rep(JJ11.subs(t,t0),ev)+128*a*q*r**2*N11*(12*q**2-r)/(3*b*D))==0
assert cancel(rep(JJ3.subs(t,t0),ev)+8*a*q*r**3*N3*(12*q**2-r)/(3*b*D))==0
tD=(20*q*q*r-4*b*q)/(3*r)
assert cancel(rep(JJ11.subs(t,tD).subs({a:0,i:-2*b*l/r}),se)-27216*l*q*z**6*(4*q**2+z**2))==0
assert cancel(JJ11.subs({b:0,q:0,l:0,i:a*r/3})-128*a*r**4*t)==0
checks={'__file__':str(base/'outer-beta3-early-even-tied-uniform.py')}
exec((base/'outer-beta3-early-even-tied-uniform.py').read_text(),checks)
P17=checks['P'][17]
q0,t0s=checks['q'],checks['t']
D0,Y0=checks['d'],checks['Y']
fix={D0[3]:3*Y0[3]/8,D0[7]:D0[4]*Y0[3]/4,
     D0[11]:D0[8]*Y0[3]/8,D0[9]:D0[6]*Y0[3]/8}
for _,c0 in Poly(P17.as_expr()+t0s*checks['T17'],q0,t0s).terms():
    checks['lower'](expand(c0.subs(fix,simultaneous=True)),checks['ends_N'])
x,pp,rr,bb,aa,ll,ii,UU=symbols('x pp rr bb aa ll ii UU')
def p0(e): return Poly(e,x)
Dq=p0(x**12+pp*x**8+rr*x**4+bb)
Eq=p0(aa*x**10+ll*x**6+ii*x**2)
Hq=p0(UU*(3*x**9+2*pp*x**5+rr*x)/8)
Tq=p0(UU*(2*aa*x**7+ll*x**3)/8)
QB0,RB0=divmod(p0(x**32),Dq)
QB1,RB1=divmod(-Eq*QB0,Dq)
QO0,RO0=divmod(p0(UU*x**29)-Hq*QB0,Dq)
RO1=(-Eq*QO0-Hq*QB1-Tq*QB0).rem(Dq)
assert expand(RO0.nth(5)-UU*RB0.nth(8)/4)==0
assert RO1.nth(11)==0
assert expand(RO1.nth(7)-UU*RB1.nth(10)/4)==0
assert expand(RO1.nth(3)+UU*aa*RB0.nth(8)/4
              -UU*(RB1.nth(6)+2*aa*RB0.nth(8))/8)==0
print('247: bounded low/high feedback has the stated rank and exact baseline gap.')
