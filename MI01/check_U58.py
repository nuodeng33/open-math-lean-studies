"""Boundary checks for U58, importing the unchanged frozen check_U57.py.
Use python3 -I check_U58.py alongside check_U57.py.
"""
from hashlib import sha256
from pathlib import Path
import runpy
from fractions import Fraction as F

source = Path(__file__).with_name("check_U57.py")
assert sha256(source.read_bytes()).hexdigest() == \
    "c5aef3e8234d82b473f553aafa6644d2bc106ceba3430c3b2b17390da52de4ef"
u = runpy.run_path(str(source))
for B in [False, True]:
    for i,P in enumerate(u["build"](B)):
        H = u["project"](P)
        assert min(map(min,H))>=0
        assert max(row[-1] for row in H)>0
        if B:                           # outer edge X'=1, corner X'=Y'=1
            assert max(H[-1])>0 and H[-1][-1]>0
        else:                           # lower edge Y'=0
            assert max(row[0] for row in H)>0
    print("chart", "B" if B else "A","edges PASS")
# At t=1 in chart A, the scaled transform has an extra vanishing
# (1-r); evaluate the unscaled rational functions after coalescence.
y=F(11,10)
a=F(2,5)
j=1+y+y*y
p=(1+2*y+3*y*y)/(2*j*j)
gpp=(3+4*y+3*y*y)/(4*j*j) - (1+2*y+3*y*y)*(2+y)/(2*j**3)
q=(y*y-1)*(y**4+4*y**3+11*y*y+4*y+1)/(16*j**4)
A=-gpp/2+(1+a)*q
B=a*(p-1/j+A)-q*(a+1)**2
C=-p-q*(a+1)**2+(8+4*y+y*y+a)*A
vals=q,A,B,C
assert vals==(F(133865025,48014450884), F(1153384885,48014450884),
              F(383040985,48014450884),F(18610283797,960289017680))
print("coalescence PASS",vals)
