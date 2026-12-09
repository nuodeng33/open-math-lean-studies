"""Exact simultaneous even and odd drift conjugation, with feedback kept."""
from pathlib import Path
s=Path(__file__).with_name('mf25-resonance-mixed-odd-drift.py').read_text()
exec(s[:s.index('shift={')])
shift={a:a+3*A/8,l:l+p*A/4,i:i+r*A/8,
       h:h+3*U/8,k:k+p*U/4,J0:J0+r*U/8,
       u:u+A*h/4+U*a/4+3*A*U/32,
       v:v+A*k/8+U*l/8+p*A*U*y,
       F:F+7*A*U/8}
def base(z):return z.subs({A:0,U:0},simultaneous=True)
def drift(z):return S.expand(z.subs(shift,simultaneous=True))
raw={n0:read(D) for n0,D in [*L.items(),*Q.items()]}
# r10 first even residue remains invariant under the even drift.
rho=base(read(R10))
assert S.expand(drift(read(R10))-rho)==0
e=drift(raw[11])-base(raw[11])
print('low11 residual',S.factor(e),flush=True)
ans=S.solve(S.Poly(S.expand(e),*(z for z in X if z!=y)).coeffs(),y)
print('cross correction',ans,flush=True)
shift[v]=shift[v].subs(y,S.Rational(1,32))
for n0,z in raw.items():
 e=S.factor(drift(z)-base(z))
 print(n0,'all-drift residual',e,flush=True)
delta={k:S.expand(drift(x)-base(x)) for k,x in raw.items()}
# The same row numbers 17,18,15 are high coefficients, while 9,5,6,7,3 are low.
wanted={7:(A*(base(raw[9])+nu*rho)+U*rho)/4,
        3:(A*base(raw[5])+U*base(raw[6]))/8,
        15:(A*base(raw[17])+U*base(raw[18]))/2}
for n0,v0 in delta.items():
 assert S.expand(v0-wanted.get(n0,0))==0
print('verified: only residual forcing on solutions is (A*nu+U)*rho/4 in low7',flush=True)
