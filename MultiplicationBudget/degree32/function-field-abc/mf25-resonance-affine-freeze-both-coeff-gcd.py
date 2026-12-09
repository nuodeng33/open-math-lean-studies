"""Exact CRT b-gcds at the three remaining odd frozen coefficient supports."""
from pathlib import Path
from pickle import load
from sys import argv
argv[:]=[argv[0],'3','13','55']
S=Path(__file__).with_name('mf25-mixed-degree7-crt-fibers.py').read_text()
a=S.index('P,G,M,R=load(');z=S.index('Z=fmpq_mpoly_ctx',a)
S=S[:a]+'''
C,A,B,_,_,_,_,R=load(open('/tmp/mf25-resonance-affine-freeze-linear-refine.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
def br(x): return {k[:2]:v for k,v in x.items()}
P=br(C); G=br(W); R=br(R)
M={'a':br(A),'b':br(B)}
'''+S[z:]
S=S.replace('range(6)','range(len(PP)-2)').replace("out=[]\nfor fac","origPP,origMM=PP,MM\nout=[]\nfor fac")
S=S.replace("if force and dr not in force:continue", """if force and dr not in force:continue
 Q=[trim([list(fmpq_poly(v)%fr) for v in row]) for row in [origPP,*origMM]]
 Q=[x for x in Q if x]
 assert Q
 Q.sort(key=len);PP,*MM=Q""")
S=S.replace('mf25-mixed-degree7-crt-fibers','mf25-resonance-affine-freeze-both-coeff-gcd')
S=S.replace("if u:print('residue r,b',fr,H,flush=True)","if u:print('surviving coefficients saved for exact source audit',flush=True)")
exec(S)
