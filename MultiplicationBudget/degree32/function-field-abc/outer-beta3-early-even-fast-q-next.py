"""Check the strong faster-q cone after restoring all frozen inputs."""
from pathlib import Path
p=Path(__file__).with_name('outer-beta3-early-even-next-tie.py')
exec(p.read_text())

def first_weight(f):
    val=0
    for powers,c in Poly(f,*boxes).terms():
        if not c: continue
        m0=sum(boxes[z][0]*ee for z,ee in zip(boxes,powers))
        n0=sum(boxes[z][1]*ee for z,ee in zip(boxes,powers))
        assert m0>=3 and m0+2*n0>=5
        if (m0,n0)==(3,1):
            for z,ee in zip(boxes,powers): c*=z**ee
            val+=c
    return expand(val)

# Use residues at the affine weight, not substitutions into untruncated rows.
fast={d[2]:0,d[3]:3*Y[3]/8,d[4]:0,d[7]:0,d[9]:Y[3]*d[6]/8}
for name,f in [
    ('A0',A0),
    ('R t slope',E.coeff_monomial(t)),
    ('R q² coefficient',E.coeff_monomial(q*q)),
]:
    assert expand(first_weight(f).subs(fast))==0, name
for j in range(2):
    first_weight(E.coeff_monomial(q**j))
assert expand(E.coeff_monomial(q**3)-Q(64,5)*delta+Q(44,5)*S)==0
print('212: on the corrected faster-q profile, A0 and the t and q² coefficients of R cancel at e+3.')
print('212: lower q coefficients have order >=e+3, and R q³ leaves precisely the frozen 64*Delta/5 at weight 5.')
