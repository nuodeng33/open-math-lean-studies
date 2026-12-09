from pathlib import Path
s=Path(__file__).with_name('mf25-resonance-p0-low-singular-high.py').read_text()
exec(s[:s.index('K0=[]')])
for label,X in [('J coefficient',j1),('s coefficient',s1),('s intercept',s0),('gcd in s coefficients',s0.gcd(s1))]:
 print(label,[(str(x),e) for x,e in X.factor()[1]],flush=True)
