from pathlib import Path
from pickle import load,dump
ss=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(ss[:ss.index('from sympy import groebner')])
A,_=load(open('/tmp/mf25-supra-mixed-pone-affine-1.pkl','rb'))
R=[(dict(x.numer),dict(x.denom)) for x in m[1][:5]]
H9=(dict(h9.numer),dict(h9.denom))
dump((A,R,H9),open('/tmp/mf25-mixed-off-common-prefix-data.pkl','wb'))
