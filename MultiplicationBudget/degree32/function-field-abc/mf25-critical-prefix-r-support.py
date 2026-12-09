from pathlib import Path
s=Path(__file__).with_name('mf25-mixed-prefix-r-support.py').read_text().replace('mf25-mixed-prefix-','mf25-critical-prefix-')
exec(s)
