"""Whole high-e middle cone, including the frozen transition line."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-t-small-q-high-e.py').read_text())
vh=((Q(2,3),0),(Q(2,3),Q(4,3)),(2,4),(2,0))
def middle_box(expr,W,T,power=0,lift=False,strict=False):
    for ex,cc in Poly(expr,*W).terms():
        if not cc: continue
        z0=sum(a*n for (a,b),n in zip(W.values(),ex))
        z1=sum(b*n for (a,b),n in zip(W.values(),ex))
        z2=power+ex[list(W).index(d[4])]
        if lift: z2+=ex[list(W).index(d[6])]
        gr=[z0+z1*ee+z2*mm-T(ee,mm) for ee,mm in vh]
        assert min(gr)>=0,(gr,cc,ex)
        if strict: assert max(gr)>0,(gr,cc,ex)
for jp in range(4):
    middle_box(P[18].coeff_monomial(q**jp),boxes,lambda ee,mm:ee+mm,jp)
middle_box(T18-3*d[6],boxes,lambda ee,mm:ee+mm)
for jp in range(4):
    row=expand(P[17].coeff_monomial(q**jp).xreplace(change)
               .subs({d[11]:(Jh+d[8]*Y[3])/8,d[7]:Kh+d[4]*Y[3]/4}))
    for ex,cc in Poly(row,m,Jh,Kh).terms():
        j=sum(ex)
        middle_box(cc,weights,(lambda ee,mm:3+2*ee) if j==0 else (lambda ee,mm:mm-3*(j-1)),jp,lift=True)
middle_box(DX.nth(0),weights,lambda ee,mm:3+3*ee+mm,strict=True)
for j in range(1,DX.degree()+1):
    middle_box(DX.nth(j),weights,lambda ee,mm:ee+2*mm-3*(j-1),strict=True)
for j in range(1,Poly(F0,m).degree()+1):
    middle_box(Poly(F0,m).nth(j),weights,lambda ee,mm:ee+mm-3*(j-1),lift=True)
middle_box(f17.xreplace(change),weights,lambda ee,mm:ee+mm,lift=True)
# m-free terms, including each outer q power, on the upper cone:
vh=((Q(2,3),0),(Q(2,3),Q(4,3)),(2,4))
for jp,source in [(2,Poly(Z2,m)),(1,X),(0,Poly(F0,m))]:
    val=source.nth(0)-(2*d[2]*J if jp==1 else 0)
    middle_box(val,weights,lambda ee,mm:3+3*ee,jp,lift=True)
print('244: full high-e middle rates admit both affine bootstraps and the original R removals.')
