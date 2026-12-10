from pathlib import Path
rows={}
for line in Path('mf830-Lunit-h25-F9-curve-true-L5.log').read_text().splitlines():
    if line.startswith('MF830_F9_CURVE_L5 C5star '):
        n,v=line.split()[2:4]
        rows[int(n)]=v
if list(rows)!=list(range(24,39)) or set(rows.values())!={'0'}:
    raise ArithmeticError(rows)
print('MF830_C5STAR_MODEL_COEFFICIENTS_24_TO_38_ZERO')
