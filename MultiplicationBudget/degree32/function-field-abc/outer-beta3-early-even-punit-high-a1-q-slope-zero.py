from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())
assert expand(high23.subs(a,1)).coeff(q)==1-80*Hh
w0=expand(w.subs(Hh,Q(1,80)))
assert expand(w0-t*(24*Kh+Q(3,10)*(l+4)))==0
z0=expand(z.subs({Hh:Q(1,80),Kh:-(l+4)/80},simultaneous=True))
assert expand(z0-Q(3,40)*(l+2)**2)==0
print('281 H23 slope zero forces l=-2 by the original high row identities; 268 excludes that face.')
