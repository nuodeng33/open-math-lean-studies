from pathlib import Path
from sympy import symbols,sympify,cancel
import sys
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/tmp')
lines=(root/'mf857-AKsmall-pure-quadratic-arbitrary-freeze'/'run.log').read_text().splitlines()
B,D,U,F,Z=symbols('B DD U F Z')
loc={str(x):x for x in (B,D,U,F,Z)}
rows={}
for l in lines:
 if not l.startswith('MF857_ARBITRARY_FREEZE_PURE_QUADRATIC '):continue
 _,n,v,w,s=l.split(' ',4)
 rows[n,v,w]=sympify(s,locals=loc)
keys={(v,w) for n,v,w in rows if n=='19'}
assert len(keys)==10 and len(rows)==8*10
ns=('15','17','18','L3','L5','L6')
for v,w in keys:
 for n in ns:assert rows[n,v,w]==0,(n,v,w)
 assert cancel((2*D*Z-F-U*Z+2)*rows['L9',v,w]-B*rows['19',v,w])==0,(v,w)
print('all six constraint quadratics vanish and L9 quadratic equals B/(2+(2D-U)Z-F) times H19')
