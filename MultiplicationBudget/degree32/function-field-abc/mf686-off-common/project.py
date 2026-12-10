import pickle
from flint import fmpz_mpoly_ctx
C=fmpz_mpoly_ctx.get(('r','b','k'))
with open('mf750-wall-bounded-k-resultants.pkl','rb') as f:
 G,H,Q1,Q2,Q3,*R=[C.from_dict(d) for d in pickle.load(f)]
Y=[q//H for q in (Q1,Q2,Q3)]
def info(x):return x.degrees(),len(x.to_dict())
fs=Y[0].factor()[1]
print('off common first projection component degrees',[(info(f),e) for f,e in fs],flush=True)
gs=[y.factor()[1] for y in Y[1:]]
print('off common companion component degrees', [[(info(f),e) for f,e in a] for a in gs],flush=True)
R0=[]
for f,e in fs:
 if G.gcd(f).degrees()==f.degrees():
  print('discard plane factor of proven guard',info(f),flush=True)
  continue
 U=None
 for A in gs:
  R=C.constant(1)
  for q0,m in A:
   x=f.resultant(q0,'b')
   if not x:
    R=x
    break
   R*=x
  if R:
   U=R if U is None else U.gcd(R)
 if U is None:
  print('component no nonzero r resultant',info(f),flush=True)
 else:
  print('component r common projection',info(f),info(U),[(z.degrees()[0],e) for z,e in U.factor()[1]],flush=True)
 R0.append((f.to_dict(),None if U is None else U.to_dict()))
assert len(R0)==1
assert sorted(z.degrees()[0] for z,e in C.from_dict(R0[0][1]).factor()[1])==[1,2,28,40,55,168]
with open('mf757-wall-bounded-off-common.pkl','wb') as f:pickle.dump(R0,f)
