from pathlib import Path
import sys
piv=sys.argv.pop(1)
s=Path(__file__).with_name('mf25-mixed-degree7-exact-fibers-primitive.py').read_text().replace("P,G,M,R=load(open('/tmp/mf25-mixed-degree7-finite-pseudonorm-0.pkl','rb'))",f"Z0,G,R=load(open('/tmp/mf25-mixed-prefix-r-support-0-{piv}.pkl','rb'))\nP,*rest=Z0\nM=dict(enumerate(rest))").replace("if len(h)!=8:","if len(h)<=1:").replace("degree7-exact-fibers'+","prefix-support-fibers-"+piv+"'+")
exec(s)
