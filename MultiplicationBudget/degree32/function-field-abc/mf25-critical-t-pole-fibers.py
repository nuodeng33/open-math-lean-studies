from pathlib import Path
s=Path(__file__).with_name('mf25-critical-q-pole-nonzero-fibers.py').read_text().replace("critical-q-pole-nonzero-prefix.pkl","critical-t-pole-prefix.pkl").replace("critical-q-pole-nonzero-fibers'+","critical-t-pole-fibers'+")
exec(s)
