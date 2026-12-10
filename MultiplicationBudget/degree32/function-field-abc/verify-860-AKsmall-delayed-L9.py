from pathlib import Path
from sympy import symbols,sympify,cancel
import sys
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/tmp')
B,D,U,F,G,Z=symbols('B DD U F G Z')
loc={str(x):x for x in (B,D,U,F,G,Z)}
loc['RR']=symbols('RR')
for l in (root/'mf860-AKsmall-arbitrary-freeze-L9-first'/'run.log').read_text().splitlines():
 if l.startswith('MF860_ARBITRARY_FREEZE_LINEAR '):
  assert l.rsplit(' ',1)[1]=='0',l
log={}
for l in (root/'mf856-AKsmall-late-tR-four-row'/'run.log').read_text().splitlines():
 if l.startswith('MF856_T_R_LATE_WEIGHTED '):
  _,n,k,z=l.split(' ',3);log[n,int(k)]=sympify(z,locals=loc)
assert len(log)==24
assert cancel(log['L9',3]-B*log['19',3]/2+B*((2*D-U)*Z-F)*log['19',2]/4)==0
print('arbitrary-freeze first zero and exact L9-minus-H19 weighted cubic zero')
