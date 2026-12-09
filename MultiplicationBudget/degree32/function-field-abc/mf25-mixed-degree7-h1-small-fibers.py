"""Leave H1 zero in the model; only base denominators are inverted."""
from pathlib import Path
s=Path(__file__).with_name('mf25-mixed-degree7-exact-fibers-primitive.py').read_text().replace("degree7-finite-pseudonorm-0.pkl","degree7-h1-zero-norm.pkl").replace("if len(h)!=8:","if len(h)<=1:").replace("degree7-exact-fibers'+","degree7-h1-small-fibers'+")
exec(s)
