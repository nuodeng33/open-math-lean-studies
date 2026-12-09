"""Coupled H19/R10 envelope and the delayed t on the last bounded stratum."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-bounded-allzero-next.py').read_text())
A2,L6,P4,B12,U3=D0[2],D0[6],D0[4],D0[12],Y0[3]
C0={D0[3]:3*U3/8,D0[7]:P4*U3/4-Q(17,72)*A2**2*U3,
    D0[11]:D0[8]*U3/8,D0[9]:L6*U3/8-Q(11,24)*A2**3*U3}
def hbox(expr,target,power=0,strict=False):
    for ex,cc in Poly(expand(expr),*Bb).terms():
        if not cc:continue
        u=sum(z[0]*n for z,n in zip(Bb.values(),ex))
        v=sum(z[1]*n for z,n in zip(Bb.values(),ex))
        w=power+sum(ex[list(Bb).index(D0[j])] for j in (4,6,12))
        g=[u+v*ee+w*mm-target(ee,mm) for ee,mm in tri]
        assert min(g)>=0,(u,v,w,g,cc)
        if strict:assert g[2]>0,(u,v,w,g,cc)
H19b=Pexact[19].coeff_monomial(1).subs(C0,simultaneous=True)
mixed=U3*(-Q(2,3)*A2**3*P4+Q(13,6)*A2**2*L6+Q(11,9)*A2**5)
hbox(H19b-mixed,lambda e,m:3+3*e+m,strict=True)
for j,E0 in [(0,Pexact[19].coeff_monomial(1)),(1,Pexact[19].coeff_monomial(q0))]:
    if j:hbox(E0.subs(C0,simultaneous=True),lambda e,m:3+3*e+m,j)
    for s in (3,7,11,9):
        hbox(E0.diff(D0[s]).subs(C0,simultaneous=True),
             (lambda e,m:e+m) if s!=9 else (lambda e,m:m),j)
for j in range(4):
    E0=Pexact[17].coeff_monomial(q0**j)
    hbox(E0.subs(C0,simultaneous=True),lambda e,m:3+2*e+m,j,strict=j==0)
    for s in (3,7,11,9):
        hbox(E0.diff(D0[s]).subs(C0,simultaneous=True),
             (lambda e,m:m) if s!=9 else (lambda e,m:m-e),j)
hbox(Pexact[17].coeff_monomial(t0s).subs(C0,simultaneous=True)
     +Q(13,12)*U3*A2**2,lambda e,m:3+2*e,strict=True)
r10lin=ers[1].nth(10)
spec={pp:0,bb:0,ll:0,ii:aa*rr/3}
assert expand(r10lin.diff(pp).subs(spec)-10*aa*rr**2)==0
assert expand(r10lin.diff(bb).subs(spec)+Q(16,3)*aa*rr)==0
assert expand(ers[3].nth(10).subs(spec)+Q(19,3)*aa**3*rr**2)==0
lp,bp,ap,pp0=symbols('lp bp ap pp0')
sol=solve([Q(13,6)*lp-Q(2,3)*pp0+Q(11,9)*ap,
           -3*lp+10*pp0-Q(16,3)*bp-Q(19,3)*ap],(lp,bp))
assert sol=={lp:Q(4,13)*pp0-Q(22,39)*ap,bp:Q(177,104)*pp0-Q(181,208)*ap}
print('256: allzero p,b rates tied by H19/R10, and both q and t delayed.')
