"""Positive-q high-e cone: recover the R11 frozen obstruction."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-t-high-e-low-r11.py').read_text())
vh=((Q(2,3),0),(Q(6,5),Q(4,5)),(2,0))
def high_box(expr,W,T,power=0,lift=False,strict=False):
    for ex,cc in Poly(expr,*W).terms():
        if not cc: continue
        z0=sum(a*n for (a,b),n in zip(W.values(),ex))
        z1=sum(b*n for (a,b),n in zip(W.values(),ex))
        z2=power+ex[list(W).index(d[4])]
        if lift: z2+=ex[list(W).index(d[6])]
        gr=[z0+z1*ee+z2*mm-T(ee,mm) for ee,mm in vh]
        assert min(gr)>=0,(gr,expr)
        if strict: assert gr[0]>0 or gr[2]>0,(gr,expr)
for jp in range(4):
    high_box(P[18].coeff_monomial(q**jp),boxes,lambda ee,mm:ee+mm,jp)
high_box(T18-3*d[6],boxes,lambda ee,mm:ee+mm)
Mu,Jh,Kh=symbols('Mu Jh Kh')
for jp in range(4):
    S17=P[17].coeff_monomial(q**jp).xreplace(change)
    S17=expand(S17.subs({d[11]:(Jh+d[8]*Y[3])/8,d[7]:Kh+d[4]*Y[3]/4}))
    for ex,cc in Poly(S17,m,Jh,Kh).terms():
        jj=sum(ex)
        high_box(cc,weights,(lambda ee,mm:5-ee+mm) if jj==0 else (lambda ee,mm:mm-3*(jj-1)),jp,lift=True)
high_box(DX.nth(0),weights,lambda ee,mm:5+2*mm,strict=True)
for jp in range(1,DX.degree()+1):
    high_box(DX.nth(jp),weights,lambda ee,mm:ee+2*mm-3*(jp-1),strict=True)
print('235: high-e positive-q triangle recovers M=5-e and the R11 contradiction unless the pivot is even.')
