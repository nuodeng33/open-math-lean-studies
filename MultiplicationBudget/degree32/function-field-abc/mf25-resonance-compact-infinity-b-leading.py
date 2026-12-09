from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W,D,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'))
rd=lambda P:K.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
W,D,DD,S,N,T=map(rd,(W,D,DD,S,N,s0))
P,Q=S//W,N//DD
assert S%W==0 and N%DD==0
def fc(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in F.to_dict().items() if e[j]==k})
H={str(j):rd(rows[j]) for j in (19,18,15)}
V={'W':W,'D':D,'P':P,'Q':Q,'s0':T,**H}
outline={}
for j,coord in enumerate(('b','r','J','q')):
 print('coordinate pole',coord,flush=True)
 A={}
 for name,F in V.items():
  g=fc(F,j,F.degrees()[j])
  A[name]=g.to_dict()
  fac=[(f.degrees(),m,str(f) if f.total_degree()<6 else '') for f,m in g.factor()[1]]
  print(name,'coordinate degree',F.degrees()[j],'leading factors',fac,flush=True)
 outline[coord]=A
dump(outline,open('/tmp/mf25-resonance-compact-infinity-leading.pkl','wb'))
