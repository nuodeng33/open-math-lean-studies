from pathlib import Path
s=Path(__file__).with_name('mf25-resonance-p0-low-singular-project.py').read_text()
exec(s[:s.index("print('high")])
v=V['freeze']
assert v.degrees()[names.index('q')]==0 and v.degrees()[names.index('tau')]==1
p=sat(c(v,'tau',1),G)
assert p.total_degree()==0
print('frozen tau affine unit independent q')
