"""Check the generic label cannot turn arbitrary free q into a solution."""
from pathlib import Path
s=Path(__file__).with_name('mf25-resonance-active-low-singular-project.py').read_text()
exec(s[:s.index('print(')])
z=V['freeze']
T=c(z,'tau',1)
assert T and z.degrees()[4]==0 and z.degrees()[6]==1
u=sat(T,G)
print('freeze tau coefficient left after guard saturation:',u.degrees(),flush=True)
assert u.total_degree()==0
