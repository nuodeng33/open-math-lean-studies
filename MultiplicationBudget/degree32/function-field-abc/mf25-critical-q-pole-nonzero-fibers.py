from pathlib import Path
s=Path(__file__).with_name('mf25-mixed-degree7-exact-fibers-primitive.py').read_text().replace("P,G,M,R=load(open('/tmp/mf25-mixed-degree7-finite-pseudonorm-0.pkl','rb'))","V,G,R=load(open('/tmp/mf25-critical-q-pole-nonzero-prefix.pkl','rb'))\nP,*rest=V\nM=dict(enumerate(rest))").replace("if len(h)!=8:","if len(h)<=1:").replace("degree7-exact-fibers'+","critical-q-pole-nonzero-fibers'+")
exec(s)
