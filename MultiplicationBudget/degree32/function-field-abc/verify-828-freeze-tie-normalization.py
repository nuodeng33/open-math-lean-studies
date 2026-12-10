from pathlib import Path
from sympy import symbols, expand, cancel, Rational, sympify
A,F,G,U,b,Z,S,P,L,D=symbols('A F G U B Z S P LL delta')
def get(path,prefix):
    lines=[x[len(prefix):] for x in Path(path).read_text().splitlines() if x.startswith(prefix)]
    if len(lines)!=1:
        raise ArithmeticError(prefix)
    return sympify(lines[0])
log='mf802-m2-next-weight.log'
ms=get(log,'MF802_LAMBDA_P_S_ONE_FREEZE L9 ')-b*get(log,'MF802_LAMBDA_P_S_ONE_FREEZE H15 ')/2
c3=get(log,'MF802_P3_ONE_FREEZE L9 ')-b*get(log,'MF802_P3_ONE_FREEZE H15 ')/2
a2=get('mf818-Lunit-h25-A-axis-lambda-geometry.log','MF818_EXACT_PURE_A_AXIS_LAMBDA_GEOMETRY C9 PP ')
a3=get('mf819-Lunit-h25-A-axis-weighted-geometry.log','MF819_GEOMETRY_WEIGHT_AXIS C9 3 0 ')
parts=[
    Rational(15,2)*b*(S+2*F*U-G)/(3*U)*(-U*P**3/3),
    a2.subs(A,S/(3*U))/S*(-3*U*P**3),
    ms*(-3*U*P**3),
    a3.subs(A,S/(3*U))*P**3,
    c3*P**3,
]
if cancel(sum(parts))!=0:
    raise ArithmeticError([expand(x) for x in parts])
print('MF828_FIRST_FREEZE_F9_TIE_L9_EARLY_CANCELLATION_OK')
