from pathlib import Path
s=Path(__file__).with_name('mf25-mixed-prefix-low-rank-regular-fibers.py').read_text().replace("prefix-low-rank-regular-project.pkl","prefix-low-rank-zero-t.pkl").replace("prefix-low-rank-regular-fibers","prefix-low-rank-zero-t-fibers")
exec(s)
