"""Original low R3 rejects the subfrozen and equality q² interface."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-q-interface-scalar.py').read_text())
assert expand(Rodd1.nth(3)
              +U1*a1*P0(x0**32).rem(Dfull).nth(8)/4
              -U1*(RB1.nth(6)+2*a1*P0(x0**32).rem(Dfull).nth(8))/8)==0
xx3,zz3,ll3,UU3,kk3=symbols('xx3 zz3 ll3 UU3 kk3')
def Pr(expr):
    return Poly(expr,xx3)
r3=-3*zz3**2; b3=-Q(9,2)*zz3**3
D3=Pr(xx3**12+r3*xx3**4+b3)
E3=Pr(ll3*(xx3**6-3*zz3*xx3**2))
H03=Pr(UU3*(3*xx3**9+r3*xx3)/8)
T13=Pr(UU3*ll3*xx3**3/8)
J3=Q(3,2)*UU3*ll3**2/zz3-16*b3*kk3/r3
HJ=Pr(kk3*xx3**5+J3*xx3/8)
Qes=[];Res=[]
eqr=Pr(0);oqr=Pr(0)
for j0 in range(4):
    expr=(Pr(xx3**32) if j0==0 else Pr(0))-E3*eqr
    eqr,rer=divmod(expr,D3);Qes.append(eqr);Res.append(rer)
    expr=(Pr(UU3*xx3**29) if j0==0 else Pr(0))-E3*oqr-H03*Qes[j0]
    if j0>=1:expr-=T13*Qes[j0-1]
    if j0>=2:expr-=HJ*Qes[j0-2]
    oqr,ror=divmod(expr,D3)
    if j0==2:
        assert expand(ror.nth(5)-UU3*Res[j0].nth(8)/4)==0
assert expand(ror.nth(3)-UU3*Res[3].nth(6)/8+Q(9,8)*UU3*ll3**3*zz3**2)==0
print('241: original R3 leaves a nonzero cubic independently of the leading K7 correction.')
