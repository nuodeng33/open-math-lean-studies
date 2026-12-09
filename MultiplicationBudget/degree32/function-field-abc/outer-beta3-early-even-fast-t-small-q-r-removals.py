"""Sharper constant-in-t orders remove the second small-q gap bound."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-t-small-q-gap.py').read_text())
triangle(Poly(F0,m).nth(1),weights,lambda ee,mu:ee+mu)
triangle(f17.xreplace(change),weights,lambda ee,mu:ee+mu)
lower(f19.xreplace(change),ends_0)
triangle(T18-3*d[6],boxes,lambda ee,mu:ee+mu)
Jx,Kx=symbols('Jx Kx')
def tri6(expr,T,power=0):
    for ex,cc in Poly(expr,*weights).terms():
        if not cc: continue
        z0=sum(a*n for (a,b),n in zip(weights.values(),ex))
        z1=sum(b*n for (a,b),n in zip(weights.values(),ex))
        z2=power+ex[list(weights).index(d[4])]+ex[list(weights).index(d[6])]
        assert min(z0+z1*ee+z2*mu-T(ee,mu) for ee,mu in vertices)>=0
for jq in range(4):
    row=P[17].coeff_monomial(q**jq).xreplace(change)
    row=row.subs({d[11]:(Jx+d[8]*Y[3])/8,d[7]:Kx+d[4]*Y[3]/4})
    for ex,cc in Poly(expand(row),m,Jx,Kx).terms():
        jtot=sum(ex)
        if jtot==0:
            tri6(cc,lambda ee,mu:3+2*ee+mu,jq)
        else:
            tri6(cc,lambda ee,mu:mu-3*(jtot-1),jq)
print('228: H18 lifts d6, restoring a full mu gain in H17; the second quadratic holds for every t pole.')
