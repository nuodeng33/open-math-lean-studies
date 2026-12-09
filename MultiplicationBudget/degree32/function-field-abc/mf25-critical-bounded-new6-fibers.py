from pathlib import Path
from sys import argv
tag=argv.pop(1)
s=Path(__file__).with_name('mf25-mixed-prefix-low-rank-regular-fibers.py').read_text()
s=s[:s.index('exec(s)')]
exec(s)
exec(s.replace('mf25-mixed-prefix-low-rank-regular-project.pkl',f'mf25-critical-bounded-new6-{tag}.pkl').replace('mf25-mixed-prefix-low-rank-regular-fibers',f'mf25-critical-bounded-new6-{tag}-fibers'))
