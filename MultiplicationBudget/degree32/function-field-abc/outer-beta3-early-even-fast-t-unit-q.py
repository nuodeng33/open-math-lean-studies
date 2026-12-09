"""Exact unit-q pivots and frozen balance for the faster-t chart."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-t-uniform-ridge.py').read_text())
assert expand(c9-(d[2]*Y[2]-d[4]-Y[2]**2+Y[4]))==0
def strict_endpoints(expr,elo,ehi,T):
    for u,v in monomials(expr):
        a0=u+elo*v-T(elo); a1=u+ehi*v-T(ehi)
        assert a0>=0 and a1>=0 and (a0>0 or a1>0),(u,v,a0,a1)
for idx in range(DX.degree()+1):
    strict_endpoints(DX.nth(idx),0,Q(2,3),lambda a:3+3*a-idx*(3+2*a))
strict_endpoints(DX.nth(1),0,2,lambda a:a)
Lmod=expand(L5.subs({p0:0,b0:0,h0:(m+3*U0)/8,symbols('j0'):(Jr+r0*U0)/8}))
assert expand(Lmod-r0**2*(r0*m-3*Jr)/8)==0
# Remove the possible order-5 or order-e block before using strict
# endpoint bounds. The displayed blocks use unrestricted p and b.
linear_blocks=[-20*(9*d[2]*d[4]-d[6]),
  2*(d[10]+68*d[2]*d[4]**2-6*d[2]*d[8]-18*d[4]*d[6]),
  -5*d[4]**2*(5*d[2]*d[4]-3*d[6])]
const_blocks=[-10*d[4]*delta,
  -Q(3,4)*Y[2]*J+8*d[4]**2*delta,
  -Q(5,2)*d[4]**3*delta]
for PP,ll,cc in zip((Poly(Z2,m),X,Poly(F0,m)),linear_blocks,const_blocks):
    c0=PP.nth(0)-(2*d[2]*J if PP is X else 0)
    strict_endpoints(c0-cc,Q(2,3),2,lambda a:5)
    strict_endpoints(PP.nth(1)-ll,Q(2,3),2,lambda a:a)
Q0,RR,DD=symbols('Q0 RR DD')
assert expand(Q(64,5)*Q0**3*DD-Q(16,15)*Q0*RR*DD-Q(16,15)*Q0*(12*Q0**2-RR)*DD)==0
print('225: unit q preserves the affine pivots; the frozen contribution is 16*q*(12*q²-r)*Delta/15.')
