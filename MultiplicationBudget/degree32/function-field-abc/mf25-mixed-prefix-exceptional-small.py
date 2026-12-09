from pathlib import Path
import sys
tag=sys.argv.pop(1)
s=Path(__file__).with_name('mf25-mixed-degree7-exact-fibers-primitive.py').read_text().replace("degree7-finite-pseudonorm-0.pkl",f"prefix-exceptional-{tag}.pkl").replace("if len(h)!=8:","if len(h)<=1:").replace("degree7-exact-fibers'+","prefix-exceptional-fibers-"+tag+"'+")
exec(s)
