"""Exact b-gcd and rank bounds on the q19 common curve at remaining odd r supports."""
from pathlib import Path
from sys import argv
from pickle import load
i=int(argv[1])
S=Path(__file__).with_name('mf25-mixed-degree7-crt-fibers.py').read_text()
a=S.index('P,G,M,R=load(');z=S.index('Z=fmpq_mpoly_ctx',a)
intro=f'''
from flint import fmpq_mpoly_ctx
C,GF,lc,data=load(open('/tmp/mf25-resonance-affine-q19-curve-determinant-split.pkl','rb'))
E,R,_=data[{i}]
_,T,Y,_,_=load(open('/tmp/mf25-resonance-one-parameter-common-zero-resultants.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J0'))
def co(x,j):return K.from_dict({{(a,b,0):v for (a,b,k),v in x.to_dict().items() if k==j}})
def br(x):return {{k[:2]:v for k,v in x.items()}}
T=K.from_dict(T); S0,S1,S2=(co(T,j) for j in range(3))
M={{'pair determinant factor':br(E)}}
for j in (18,15):
 L=K.from_dict(Y[j]);u,v=co(L,1),co(L,0)
 Q=S0*u*u-S1*u*v+S2*v*v
 # This polynomial is necessary even if the projection slope vanishes.
 M[j]=br(Q.to_dict())
P=br(C);G=br(GF);R=br(R)
'''
argv[:]=[argv[0],'1','55','137','271']
S=S[:a]+intro+S[z:]
S=S.replace('range(6)','range(len(PP)-2)').replace("out=[]\nfor fac","origPP,origMM=PP,MM\nout=[]\nfor fac")
S=S.replace("if force and dr not in force:continue", """if force and dr not in force:continue
 Q=[trim([list(fmpq_poly(v)%fr) for v in row]) for row in [origPP,*origMM]]
 Q=[x for x in Q if x]
 if not Q:
  print('all b rows vanish, retain support',dr,flush=True);continue
 Q.sort(key=len);PP,*MM=Q""")
S=S.replace('mf25-mixed-degree7-crt-fibers',f'mf25-resonance-affine-q19-curve-odd-fibers-{i}')
S=S.replace("if u:print('residue r,b',fr,H,flush=True)","if u:print('reconstructed coefficients saved for exact source audit',flush=True)")
exec(S)
