"""Exact H18 support gives the leading tied-pole obstruction for 0<a<1."""
from pathlib import Path
src=Path(__file__).with_name('outer-beta3-exact-high-weights.py').read_text()
exec(src[:src.index('for n,expr in H.items():')])
R=Poly(H[18].subs(d[5],D7exact),q,t)
assert R.coeff_monomial(q**3)==-64*d[2]+24*Y[2]
assert {m for m,c in R.terms() if c}=={(3,0),(2,0),(1,0),(0,1),(0,0)}
for (i,j),Cij in R.terms():
    if i==3:
        continue
    if j==1:
        Cij=expand(Cij-3*d[3]**2)
    # Specialization test at two endpoints: weights affine in a.
    # At a=0 the positive odd slots are bounded below by 0;
    # at a=1 they are bounded below by 1.
    for powers,c in Poly(Cij,*ds,*ys0).terms():
        if not c:
            continue
        def wt(a):
            dw={2:2,3:a,4:0,5:0,6:2,7:a,8:0,9:a,10:2,11:3,12:0}
            return sum(p*dw[i] for i,p in enumerate(powers[:len(ds)],2))+sum(
                p*i for i,p in enumerate(powers[len(ds):],2))
        assert wt(0)>=0 and wt(1)>=2, ((i,j),powers)
        if j==1:
            assert wt(0)>0 or wt(1)>2, ((i,j),powers)
print('Uniform H18 q^3 valuation >=2; q^2,q,1 valuations >=2a.')
print('H18 t coefficient is 3*d3^2 plus terms of order >2a for 0<a<1.')
S=Poly(H[17].subs(d[5],D7exact),q,t)
assert S.coeff_monomial(q**3)==-64*d[3]+24*Y[3]
R=Poly(S.coeff_monomial(t)-6*d[3]*d[4]-3*d[7],*ds,*ys0)
for powers,c in R.terms():
    if not c:continue
    dw={2:2,3:1,4:0,5:0,6:2,7:1,8:0,9:1,10:2,11:3,12:0}
    assert sum(p*dw[i] for i,p in enumerate(powers[:len(ds)],2))+sum(
        p*i for i,p in enumerate(powers[len(ds):],2))>1
print('The only H17 t-slope terms of order <=a are 6*d3*d4+3*d7.')
for (i,j),Cij in S.terms():
    if i==3 or j==1:
        continue
    for powers,c in Poly(Cij,*ds,*ys0).terms():
        if not c:
            continue
        assert sum(p*dw[i] for i,p in enumerate(powers[:len(ds)],2))+sum(
            p*i for i,p in enumerate(powers[len(ds):],2))>=1
print('H17 q^2,q,1 coefficients have order at least a.')
