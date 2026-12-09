"""Use the exact low R5 to exclude the J residual required by 221."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-tied-j-residual.py').read_text())
vT = Poly(expand((T17-3*(d[7]-d[4]*Y[3]/4)).xreplace(change)),m)
slopes(vT.nth(0),3,2)
for j in range(1,vT.degree()+1):
    slopes(vT.nth(j),0,0)
xx,p0,r0,b0,h0,k0,j0,U0,Jr=symbols('x p0 r0 b0 h0 k0 j0 U0 Jr')
D=xx**12+p0*xx**8+r0*xx**4+b0
QQ,R0=divmod(Poly(xx**32,xx),Poly(D,xx))
linear=Poly(U0*xx**29-(h0*xx**9+k0*xx**5+j0*xx)*QQ.as_expr(),xx).rem(Poly(D,xx))
L5=linear.nth(5)-(U0-2*h0)*R0.nth(8)
guard=4*b0*p0+p0**4-6*p0*p0*r0+3*r0*r0
assert expand(L5.subs({h0:3*U0/8,k0:p0*U0/4,j0:(Jr+r0*U0)/8})+Jr*guard/8)==0
# One odd factor and at most one class-2 factor are the only
# configurations not automatically at least 3+2e. Class-0
# positive frozen data of order >=4 only raise the bound.
for odd,intercept,slope in [(1,3,1),(3,3,0)]:
    for ev in (0,1):
        if (odd+2*ev)%4!=3 or (odd,ev)==(3,0):
            continue
        assert intercept>=3 and intercept+Q(2,3)*(slope+ev)>=Q(13,3)
print('222: original low R5 linearization is -J*(4bp+p^4-6p²r+3r²)/8 after the H17 and m replacements.')
