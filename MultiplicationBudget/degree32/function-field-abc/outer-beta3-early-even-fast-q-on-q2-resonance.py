"""Rational square class at the low-m q² interface."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-q-half-gap.py').read_text())
# The monomials in H18 q² of first weight e decide the interface
# between the two sources -20*d6*q² and 3*d6*t.
out=0
for ex,cc in Poly(P[18].coeff_monomial(q*q),*boxes).terms():
    if not cc: continue
    i0=sum(z[0]*j for z,j in zip(boxes.values(),ex))
    i1=sum(z[1]*j for z,j in zip(boxes.values(),ex))
    assert i0>=0 and i0+2*i1>=2
    if (i0,i1)==(0,1):
        for z,j in zip(boxes,ex): cc*=z**j
        out+=cc
assert expand(out.subs(fastq)+20*d[6])==0
kap,alpha=symbols('kap alpha')
assert cancel((10*alpha*(kap-Q(20,3))-16).subs(alpha,(3*kap-20)/64)-Q(15,32)*((kap-Q(20,3))**2-Q(512,15)))==0
assert Q(512,15)/30==Q(16,15)**2
assert Q(20,3)**2!=Q(512,15)
print('239: low-m loss at the q² interface would force square class 30 in the original residue field.')
