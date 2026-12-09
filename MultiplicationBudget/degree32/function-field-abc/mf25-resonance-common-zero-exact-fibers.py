"""Apply exact CRT b-gcd verifier to residual common-zero supports."""
from pathlib import Path
from sys import argv
i=int(argv.pop(1))
H=Path(__file__).with_name('mf25-mixed-degree7-crt-fibers.py').read_text()
intro=f'''
P,RR,R=load(open('/tmp/mf25-resonance-common-zero-exact-norms-{i}.pkl','rb'))
_,_,Z,_,_=load(open('/tmp/mf25-resonance-one-parameter-common-zero-resultants.pkl','rb'))
G={{k[:2]:v for k,v in Z[19].items() if k[2]==1}}
M=dict(enumerate(RR))
'''
start=H.index("P,G,M,R=load(")
end=H.index('Z=fmpq_mpoly_ctx',start)
H=H[:start]+intro+H[end:]
H=H.replace('mf25-mixed-degree7-crt-fibers',f'mf25-resonance-common-zero-exact-fibers-{i}').replace('range(6)','range(len(PP)-2)')
H=H.replace("out=[]\nfor fac", "origPP,origMM=PP,MM\nout=[]\nfor fac")
H=H.replace("if force and dr not in force:continue", """if force and dr not in force:continue
 Q=[trim([list(fmpq_poly(v)%fr) for v in row]) for row in [origPP,*origMM]]
 Q=[x for x in Q if x]
 if not Q:
  print('all b rows vanish',dr,flush=True);continue
 Q.sort(key=len);PP,*MM=Q""")
exec(H)
