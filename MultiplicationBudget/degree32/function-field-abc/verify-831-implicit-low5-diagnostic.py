from pathlib import Path
log=Path('mf831-Lunit-h25-F9-curve-implicit-low5.log').read_text().splitlines()
stages=[int(s.split()[1]) for s in log if s.startswith('MF831_TRUE_HSOLVE ')]
rows={int(s.split()[1]):s.split()[2] for s in log if s.startswith('MF831_TRUE_F9_CURVE_C5STAR ')}
if stages!=list(range(1,11)) or list(rows)!=list(range(24,41)) or set(rows.values())!={'0'}:
    raise ArithmeticError((stages,rows))
print('MF831_TRUE_RESIDUAL_SUBSOLVE_LOW5_DIAGNOSTIC_OK')
