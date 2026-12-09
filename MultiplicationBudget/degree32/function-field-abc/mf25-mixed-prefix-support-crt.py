"""Exact CRT fibers on the chart with original prefix and a linear q pivot."""
from pathlib import Path
import sys
piv=sys.argv.pop(1)
s=Path(__file__).with_name('mf25-mixed-degree7-crt-fibers.py').read_text().replace("P,G,M,R=load(open('/tmp/mf25-mixed-degree7-finite-pseudonorm-0.pkl','rb'))",f"Z0,G,R=load(open('/tmp/mf25-mixed-prefix-r-support-0-{piv}.pkl','rb'))\nP,*rest=Z0\nM=dict(enumerate(rest))").replace("degree7-crt-fibers'","prefix-support-crt-"+piv+"'").replace("for j in range(6):","for j in range(len(PP)-2):")
s=s.replace("if force and dr not in force:continue","if force and dr not in force:continue\n if dr==3 and mult==3 and piv=='23':continue")
exec(s)
