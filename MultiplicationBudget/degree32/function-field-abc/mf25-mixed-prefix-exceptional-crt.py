from pathlib import Path
import sys
tag=sys.argv.pop(1)
s=Path(__file__).with_name('mf25-mixed-degree7-crt-fibers.py').read_text().replace("degree7-finite-pseudonorm-0.pkl",f"prefix-exceptional-{tag}.pkl").replace("degree7-crt-fibers'","prefix-exceptional-crt-"+tag+"'").replace("for j in range(6):","for j in range(len(PP)-2):")
exec(s)
