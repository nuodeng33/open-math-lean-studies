from pathlib import Path
f=Path(__file__).with_name('mf25-resonance-original-leading-rows.py').read_text()
exec(f[:f.index("dump((tuple")])
def pr(z):return z.evaluate([(p,0),(r,0)])
print('p=r=0 even low',pr(Lo[6]),'active',pr(c(R2,10)),flush=True)
print('p=r=0 high18',pr(R[18]),flush=True)
print('q=t=0 high18',R[18].evaluate([(p,0),(r,0),(q,0),(t,0)]),flush=True)
