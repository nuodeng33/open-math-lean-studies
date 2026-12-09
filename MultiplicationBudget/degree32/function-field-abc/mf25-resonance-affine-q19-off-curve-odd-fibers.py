"""Exact r-odd b fibers of the simultaneous q19-coefficient loss off its common curve."""
from pathlib import Path
from pickle import load
from sys import argv
argv[:]=[argv[0],'1','3','19','55','61','103']
S=Path(__file__).with_name('mf25-mixed-degree7-crt-fibers.py').read_text()
a=S.index('P,G,M,R=load(');z=S.index('Z=fmpq_mpoly_ctx',a)
S=S[:a]+'''
from flint import fmpq_mpoly_ctx
_,_,_,_,m0,m1,R,_=load(open('/tmp/mf25-resonance-affine-J-pivot-loss.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
def br(x): return {k[:2]:v for k,v in x.items()}
K=fmpq_mpoly_ctx.get(('b','r'))
U=K.from_dict(br(m1)); V=K.from_dict(br(m0)); W=K.from_dict(br(W))
C=U.gcd(V)
P=(U//C).to_dict(); G=(W*C).to_dict(); R=br(R)
M={'second coeff':(V//C).to_dict()}
'''+S[z:]
S=S.replace('range(6)','range(len(PP)-2)').replace("out=[]\nfor fac","origPP,origMM=PP,MM\nout=[]\nfor fac")
S=S.replace("if force and dr not in force:continue", """if force and dr not in force:continue
 Q=[trim([list(fmpq_poly(v)%fr) for v in row]) for row in [origPP,*origMM]]
 Q=[x for x in Q if x]
 if not Q:
  print('identically zero b rows require exact separate guard analysis',dr,flush=True); continue
 Q.sort(key=len);PP,*MM=Q""")
S=S.replace('mf25-mixed-degree7-crt-fibers','mf25-resonance-affine-q19-off-curve-odd-fibers')
S=S.replace("if u:print('residue r,b',fr,H,flush=True)","if u:print('surviving coefficients saved for exact source audit',flush=True)")
exec(S)
