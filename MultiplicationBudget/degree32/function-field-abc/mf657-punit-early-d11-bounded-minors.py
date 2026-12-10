from pathlib import Path
from sympy import Poly, QQ, expand, gcdex, linear_eq_to_matrix, symbols
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
Ob=P(J*x); Vb=P(v*x**3)
Qob,Zob=(-Ob*Q0).div(D)
R=(-Ob*Qe-E*Qob-Vb*Q0).rem(D)
M0=[R.nth(n) for n in (11,7,3)]
assert expand(Zob.nth(5).coeff(J)-(-4*b*p-p**4+6*p*p*r-3*r*r))==0
# q,t bounded. Include j=1+e explicitly instead of treating the boundary
# as if it were in the interior of the valuation polytope.
data={2:(a,0,0,1),3:(h,0,1,0),4:(p,0,0,0),6:(l,0,0,1),7:(k,0,1,0),
       8:(r,0,0,0),9:(v,0,1,1),10:(i,0,0,1),11:(J,0,1,0),12:(b,0,0,0)}
weights={d[n]:v0 for n,v0 in data.items()}
weights.update({Y[n]:(symbols('Y'+str(n)),n,0,0) for n in range(2,13)})
F=H[23].subs(d[5],D7exact)
def get(verts):
    A=0
    for powers,co in Poly(F,*weights).terms():
        c,s0,e0=[sum(w[kk+1]*nn for w,nn in zip(weights.values(),powers)) for kk in range(3)]
        W=[c+(s0-1)*jj+(e0-1)*ee for jj,ee in verts]
        assert min(W)>=0,(powers,W)
        if not any(W):
            for w,nn in zip(weights.values(),powers):co*=w[0]**nn
            A+=co
    return expand(A.subs({h:0,k:0},simultaneous=True))
A0=get([(1,0),(3,0),(3,2)])
A1=get([(1,0),(3,2)])
assert A0==A1==2*v
print('interior and actual tilt-equality boundary H23 both give 2v',flush=True)
rr0={p:1,J:1,b:(-1+6*r-3*r*r)/4}
assert expand(Zob.nth(5).subs(rr0,simultaneous=True))==0
rows=[Ze.nth(6)+2*a*Z0.nth(8), *M0,A0]
W=[expand(z.subs(rr0,simultaneous=True)) for z in rows]
A,B=linear_eq_to_matrix(W,(a,l,i,v))
assert all(z==0 for z in B)
u0=A[[0,1,2,4],:].det()
u1=A[[0,1,3,4],:].det()
C,D,g=gcdex(Poly(u0,r,domain=QQ),Poly(u1,r,domain=QQ))
assert g.as_expr()==1 and (C*Poly(u0,r,domain=QQ)+D*Poly(u1,r,domain=QQ)).as_expr()==1
print('two exact four-row minors have a unit Bezout gcd',flush=True)
print('MF25_EARLIEST_D11_P_UNIT_BOUNDED_TILT_DOMAIN_EMPTY_657_OK')
