"""Exact affine and even-row checks for the first faster-q ridge."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-t-small-q-r-removals.py').read_text())
fastq={d[2]:0,d[3]:3*Y[3]/8,d[4]:0,d[7]:0,d[9]:Y[3]*d[6]/8,d[11]:d[8]*Y[3]/8}
for QQ0 in (A0,B0,E.coeff_monomial(q*q)):
    assert expand(lead(QQ0,(3,1)).subs(fastq))==0
for jj in range(2):
    lead(E.coeff_monomial(q**jj),(3,1))
assert expand(P[18].coeff_monomial(q**3)+64*d[2]-24*Y[2])==0
l0=0
for ex,c0 in Poly(T18,*boxes).terms():
    if not c0: continue
    b0=sum(z[0]*a for z,a in zip(boxes.values(),ex))
    b1=sum(z[1]*a for z,a in zip(boxes.values(),ex))
    assert b0>=0 and b0+2*b1>=2
    if (b0,b1)==(0,1):
        for z,a in zip(boxes,ex):c0*=z**a
        l0+=c0
assert expand(l0.subs(fastq)-3*d[6])==0
fe,ee,gg=symbols('f e gap')
assert expand((gg+3*fe-2).subs(gg,fe-ee)-(4*fe-ee-2))==0
print('229: strong q poles with positive relative t order obey the necessary f=(2+e)/4 ridge.')
