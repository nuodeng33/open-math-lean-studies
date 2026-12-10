from fractions import Fraction as Q
from pathlib import Path
points=((Q(1,2),Q(1)),(Q(2,3),Q(4,3)),(Q(1),Q(3,2)),(Q(1),Q(1)))
for fn in [
    lambda m,l,f,d,V,T: f-d, lambda m,l,f,d,V,T: d+f-m,
    lambda m,l,f,d,V,T: 2*f-m, lambda m,l,f,d,V,T: 4+f-3*m,
    lambda m,l,f,d,V,T: 4-m-l, lambda m,l,f,d,V,T: T-4*m,
    lambda m,l,f,d,V,T: 4+l+d-4*m,
    lambda m,l,f,d,V,T: 4+m+d-4*m,
    lambda m,l,f,d,V,T: l+m+d+f-V,
    lambda m,l,f,d,V,T: 3*m+f-V,
    lambda m,l,f,d,V,T: l+m+2*d+f-4*m,
    lambda m,l,f,d,V,T: 3*m+d+f-4*m,
]:
    v=[fn(m,2*e,2-e,2*m-2*e,2*e+2*m,4+2*e) for e,m in points]
    if min(v)<0 or max(v)<=0 or v[0]==v[3]==0:
        raise ArithmeticError(v)
def require(f, match):
    if match not in Path(f).read_text():
        raise ArithmeticError((f,match))
for tag in ('P3_ONE_FREEZE', 'LAMBDA_P_S_ONE_FREEZE', 'LATE_P_ONE_FREEZE'):
    require('mf802-m2-next-weight.log','MF802_'+tag+' Cprime 0' if tag!='LATE_P_ONE_FREEZE'
        else 'MF802_LATE_P_ONE_FREEZE Cprime F4 0')
require('mf802-m2-next-weight.log','MF802_LATE_P_ONE_FREEZE Cprime F7 0')
require('mf788-late-on-lambda-exact.log',"MF788_SENS C9 [(F4, 0), (F6, 0), (F7, 0)")
require('mf798-arbitrary-early-late-exact.log',"MF798_SENS Cprime [(F4, 0), (F6, 0), (F7, 0)")
print("MF821_STRICT_A_EARLY_E_BELOW_ONE_WEIGHTS_AND_SOURCE_ROWS_OK")
