from pathlib import Path
import sys
from sympy import symbols, sympify, cancel
B,U,Z,l=symbols('B U Z LL')
loc={str(x):x for x in (B,U,Z,l)}
s=Path(sys.argv[1]).read_text().splitlines()
assert 'MF784_UNFORCED_LAMBDA_ROWS [0, 0, 0, 0, 0, 0]' in s
assert "MF784_UNFORCED_LAMBDA_REMAINDERS {'H17': 0, 'H15': 0, 'L5': 0, 'L7': 0, 'L9': 0, 'L11': 0}" in s
assert 'MF784_EXACT_UNFORCED_AXIS_ALL_SENSITIVITIES' in s
t={}
for row in s:
 if row.startswith('MF784_EXACT_AXIS_SENSITIVITY '):
  _,a,b,v=row.split(' ',3)
  t[a,b]=sympify(v,locals=loc)
gam=l*(2*B-l)*(3*B-2*l)/(3*(4*B-l))
want={('H17','DD'):-15*l,('L5','DD'):-5*l*(3*B-l),('L11','DD'):-5*l}
for h,e in [('A',3*U),('F',-2*U),('G',1)]:
 want['H15',h]=l*e
 want['L9',h]=gam*e
 want['L7',h]=U*Z*gam*e/5
assert set(t)==set(want)
assert all(cancel(t[k]-want[k])==0 for k in want)
print('MF785_FULL_FREE_Z_LAMBDA_SENSITIVITIES_VERIFIED')
