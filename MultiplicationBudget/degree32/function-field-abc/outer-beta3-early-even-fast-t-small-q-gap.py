"""Weight-triangle certificates and the second small-q square class."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-t-small-q.py').read_text())
vertices=((0,0),(Q(2,3),0),(Q(2,3),Q(4,3)))
def triangle(expr,W,T,power=0,strict=False):
    for ex,cc in Poly(expr,*W).terms():
        if not cc: continue
        z0=sum(a*n for (a,b),n in zip(W.values(),ex))
        z1=sum(b*n for (a,b),n in zip(W.values(),ex))
        z2=power+ex[list(W).index(d[4])]
        gs=[z0+z1*ee+z2*mu-T(ee,mu) for ee,mu in vertices]
        assert min(gs)>=0, (gs,expr)
        if strict: assert max(gs[1:])>0,(gs,expr)
for jj in range(4):
    triangle(P[18].coeff_monomial(q**jj),boxes,lambda ee,mu:ee+mu,jj)
    triangle(E.coeff_monomial(q**jj),boxes,lambda ee,mu:3+ee+mu,jj)
triangle(DX.nth(0),weights,lambda ee,mu:3+3*ee+mu,strict=True)
for kk in range(1,DX.degree()+1):
    triangle(DX.nth(kk),weights,lambda ee,mu:ee+2*mu-3*(kk-1),strict=True)
G=qq**2-3*pp*qq+Q(3,2)*pp**2
assert expand(-2*(G-3*(qq-pp)**2)-(4*qq**2-6*pp*qq+3*pp**2))==0
assert expand(4*(4*qq**2-6*qq+3)-((4*qq-3)**2+3))==0
print('227: strict small-q fast-t gap forces a quadratic with square class -3 unless pivot loss already has class 3.')
