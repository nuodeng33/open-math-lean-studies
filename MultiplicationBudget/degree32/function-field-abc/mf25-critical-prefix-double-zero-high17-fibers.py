from pathlib import Path
s=Path(__file__).with_name('mf25-mixed-degree7-exact-fibers-primitive.py').read_text().replace("degree7-finite-pseudonorm-0.pkl","CRITICALPLACE.pkl").replace("if len(h)!=8:","if len(h)<=1:").replace("degree7-exact-fibers'+","prefix-double-zero-high17-fibers'+")
exec(s.replace("mf25-mixed-CRITICALPLACE.pkl","mf25-critical-prefix-double-zero-high17.pkl"))
