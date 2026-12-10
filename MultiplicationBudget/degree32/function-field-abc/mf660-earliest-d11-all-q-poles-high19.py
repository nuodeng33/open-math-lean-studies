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
G=Poly(H[19].subs(d[5],D7exact),q,t)
assert set(G.monoms())=={(1,0),(0,0)}
def get(F,verts):
    A=0
    for powers,co in Poly(F,*weights).terms():
        c,s0,e0=[sum(w[kk+1]*nn for w,nn in zip(weights.values(),powers)) for kk in range(3)]
        W=[c+(s0-1)*jj+(e0-1)*ee for jj,ee in verts]
        assert min(W)>=0,(powers,W)
        if not any(W):
            for w,nn in zip(weights.values(),powers):co*=w[0]**nn
            A+=co
    return expand(A.subs({h:0,k:0},simultaneous=True))
for verts in ([(1,0),(3,0),(3,2)],[(1,0),(3,2)]):
    assert get(G.coeff_monomial(q),verts)==2*v
    # get checks all coefficient terms for no earlier monomials.
    get(G.coeff_monomial(1),verts)
print('actual high19 is q-linear, independent of t, and at j+e its q coefficient is 2v on both regions')
print('MF25_EARLIEST_D11_Q_POLES_EMPTY_660_OK')
