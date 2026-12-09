from pathlib import Path
s=Path(__file__).with_name('mf25-mixed-degree7-crt-fibers.py').read_text()
j=s.index("P,G,M,R=load(");k=s.index("Z=fmpq_mpoly_ctx",j)
code="""
P,G,M,R=load(open('/tmp/mf25-resonance-active-low-singular-g-free-finite.pkl','rb'))
def downs(x):
 assert all(not any(k[2:]) for k in x)
 return {k[:2]:a for k,a in x.items()}
P,G,R=map(downs,(P,G,R))
M={i:downs(y) for i,y in M.items()}
"""
s=s[:j]+code+s[k:]
s=s.replace('mf25-mixed-degree7-crt-fibers','mf25-resonance-active-low-singular-g-free-fibers').replace('range(6)','range(len(PP)-2)')
exec(s)
