from pathlib import Path
from sys import argv
tag=argv.pop(1)
s=Path(__file__).with_name('mf25-mixed-degree7-exact-fibers-primitive.py').read_text()
a=s.index("P,G,M,R=load(");b=s.index("Z=fmpq_mpoly_ctx",a)
s=s[:a]+f"""
P,G,M,R=load(open('/tmp/mf25-resonance-active-low-singular-s-alt-{tag}.pkl','rb'))
def down(d):
 assert all(not any(k[2:]) for k in d)
 return {{k[:2]:v for k,v in d.items()}}
P,G,R=map(down,(P,G,R));M={{i:down(x) for i,x in M.items()}}
"""+s[b:]
s=s.replace('if len(h)!=8:','if len(h)<=1:').replace('mf25-mixed-degree7-exact-fibers',f'mf25-resonance-active-low-singular-s-alt-{tag}-fibers')
exec(s)
