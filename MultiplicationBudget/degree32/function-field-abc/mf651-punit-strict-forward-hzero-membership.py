from pathlib import Path
from sympy import Poly, QQ, cancel, expand, gcdex, solve

f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
S={p:1,h:0,k:1}
H=[expand(sum(c*q**j*t**u for (m,(j,u)),c in tables['gt'].items() if m==n).subs(S)) for n in (17,18,23,19,15)]
F=[expand(z.subs(S)) for z in lo_gt]
assert expand(H[2]-2*(v-3*a))==0
assert expand(H[3].subs(v,3*a)+6*(2*a+l))==0
T0=(20*q**2-36*q+15)/3
assert expand(H[0]-3*(t-T0))==0
def norm(z): return expand(z.subs({v:3*a,l:-2*a,t:T0},simultaneous=True))
HH,LL=[norm(z) for z in H],[norm(z) for z in F]
assert expand(HH[4]-8*a*(20*q**2-36*q+15))==0
assert LL[0].subs(r,1)==2
B0=(9*r*r-8*r+1)/(6*(r-1))
assert LL[0].coeff(b)==6*(1-r) and cancel(LL[0].subs(b,B0))==0
assert cancel(LL[2].subs({a:0,b:B0})+6*i)==0
print('a=0 would make every leading even amplitude zero',flush=True)
Q0=20*q**2-36*q+15
assert Q0.subs(q,0)==15
assert HH[1].coeff(i)==-2*q
I0=-HH[1].subs(i,0)/HH[1].coeff(i)
assert expand(HH[1].subs(i,I0).cancel())==0
assert Poly(LL[2],a,i).total_degree()==1 and LL[2].subs({a:0,i:0})==0
assert Poly(HH[1],a,i).total_degree()==1 and HH[1].subs({a:0,i:0})==0
R0=(cancel(LL[2].subs(i,I0).subs(b,B0)/a)).as_numer_denom()[0]
assert expand(R0-8*(24*q**3-60*q**2+50*q-15))==0
u0,u1,g=gcdex(Q0,R0,q)
assert g==1 and expand(u0*Q0+u1*R0)==1
print('the actual low11 residual and high15 have unit Bezout gcd')
print('MF25_STRICT_FORWARD_P_UNIT_H_ZERO_EXACT_EXCLUSION_651_OK')
