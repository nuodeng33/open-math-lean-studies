from pathlib import Path
from sympy import *
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
D_b=P(x**12+b)
O_b=P(h*x**9+k*x**5+J*x)
E_b=P(a*x**10+l*x**6+i*x**2)
V_b=P(-2*a*h*x**7+v*x**3)
Q_b,Z_b=P(x**32).div(D_b)
Q_o,Z_o=(-O_b*Q_b).div(D_b)
Q_e,Z_e=(-E_b*Q_b).div(D_b)
assert Z_o.nth(9)==2*J*b and Z_e.nth(10)==2*b*i
mix=(-O_b*Q_e-E_b*Q_o-V_b*Q_b).rem(D_b)
expected=[2*(J*i-3*a*b*k-3*b*h*l+b*v),-2*b*(2*J*a+2*h*i+3*k*l),-4*b*(J*l+i*k)]
actual=[mix.nth(11),mix.nth(7),mix.nth(3)-10*a*h*Z_b.nth(8)]
assert all(expand(x0-y0)==0 for x0,y0 in zip(actual,expected))
print('actual early low9/10 and mixed low11/7/3 verified',flush=True)
G0={2:(a,0,1),3:(h,1,1),4:(p,0,0),6:(l,0,1),7:(k,1,1),
    8:(r,0,0),9:(v,1,2),10:(i,0,1),11:(J,1,1),12:(b,0,0)}
V0={d[m]:t0 for m,t0 in G0.items()}
V0.update({Y[j]:(symbols('Y'+str(j)),j,0) for j in range(2,13)})
def leading(n,co):
 G=Poly(H[n].subs(d[5],D7exact),q,t)
 if n in (19,23):assert set(G.monoms())=={(1,0),(0,0)}
 ans=0
 for qq,cc in G.terms():
    P0=0
    for pp,v0 in Poly(cc,*V0).terms():
        u1,u2=[sum(w[i0+1]*e for w,e in zip(V0.values(),pp)) for i0 in range(2)]
        pts=[u1-co[0],u1-co[0]+2*(u2-co[1])]
        assert min(pts)>=0,(n,qq,pp,pts)
        if not any(pts):
            for w,e in zip(V0.values(),pp):v0*=w[0]**e
            P0+=v0
    ans+=expand(P0.subs({p:0,r:0,b:1,J:1},simultaneous=True))*q**qq[0]*t**qq[1]
 return expand(ans)
W=[leading(n,co) for n,co in [(17,(1,1)),(18,(0,1)),(23,(1,2)),(19,(1,2)),(15,(1,2))]]
a0=(3*k*k-2*h)/2
l0=-k
v0=9*k**3/2-6*h*k-1

Hf=[expand(z.subs({a:a0,l:l0,v:v0,i:1},simultaneous=True)) for z in W]
assert Hf[3]==6*k*k-2*q and Hf[2].subs(q,0)==-2
assert Hf[0].coeff(t)==3*k
print('high19 excludes q poles, high23 excludes q=0, then high17 excludes t poles',flush=True)
R=[expand(z.subs(q,3*k*k)) for z in Hf]
T0=solve(R[0],t)[0]
C18=cancel(R[1].subs(t,T0)).as_numer_denom()[0]
C23=cancel(R[2].subs(t,T0)).as_numer_denom()[0]
C15=cancel(R[4].subs(t,T0)).as_numer_denom()[0]
assert expand(C18+12*k*k*(216*k**6+1))==0
assert expand(C23-2*(120*h*h*k*k-180*h*k**4-1))==0
P15=3168*h*h*k**5-3024*h*k**7+768*h*k**4+8*h*k-360*k**6+30*k**3+1
assert expand(C15+6*k*P15)==0
z0,u0=symbols('z U')
Z=10*z0*z0-15*z0+18
U=216*u0*u0+1
P15z=(3168*z0*z0-3024*z0)*u0**3+(768*z0-360)*u0*u0+(8*z0+30)*u0+1
assert expand(P15.subs(h,z0*k*k)-P15z.subs(u0,k**3))==0
p=rem(rem(P15z,U,u0),Z,z0)
assert expand(p-(Rational(282,5)*u0-Rational(32,9)*z0+Rational(8,3)))==0
assert rem(Z.subs(z0,Rational(3,4)+Rational(1269,80)*u0),U,u0)==Rational(3717,5120)
print('remaining three high rows give exact nonzero scalar 3717/5120',flush=True)
print('MF25_B_ONLY_TIED_D11_ALL_RATES_EMPTY_663_OK')
