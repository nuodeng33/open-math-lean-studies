"""Reuse the exact CRT verifier for the only odd r-support of q23 loss."""
from pathlib import Path
from pickle import load
from sys import argv
argv[:]=[argv[0],'61']
S=Path(__file__).with_name('mf25-mixed-degree7-crt-fibers.py').read_text()
a=S.index('P,G,M,R=load(');z=S.index('Z=fmpq_mpoly_ctx',a)
S=S[:a]+'''
_,pairs,R,rows=load(open('/tmp/mf25-resonance-affine-q23-generic-guards.pkl','rb'))
def br(x): return {k[:2]:v for k,v in x.items()}
P=br(pairs[0][0]); G=br(rows['W']); R=br(R)
M={n:br(v) for n,(_,v) in enumerate(pairs)}
'''+S[z:]
S=S.replace('range(6)','range(len(PP)-2)').replace("out=[]\nfor fac","origPP,origMM=PP,MM\nout=[]\nfor fac")
S=S.replace("if force and dr not in force:continue", """if force and dr not in force:continue
 Q=[trim([list(fmpq_poly(v)%fr) for v in row]) for row in [origPP,*origMM]]
 Q=[x for x in Q if x]
 assert Q
 Q.sort(key=len);PP,*MM=Q""")
S=S.replace('mf25-mixed-degree7-crt-fibers','mf25-resonance-affine-q23-degree61')
S=S.replace("if u:print('residue r,b',fr,H,flush=True)","if u:print('degree-61 coefficients saved for exact determinant audit',flush=True)")
exec(S)
