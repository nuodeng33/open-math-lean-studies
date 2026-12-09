from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
_,_,rows,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
C0,_,_,I,M=load(open('/tmp/mf25-resonance-infinity-q-only-W-local5.pkl','rb'))
indexed={e:i for i,e in enumerate(I)}
for idx,n in enumerate((19,18)):
 d=max(e[4] for e in rows[n])
 for k in range(d+1):
  for i,j in ((0,0),(1,0),(0,1)):
   assert not M[idx][1][indexed[i,j,k]]
 print(n,'all coefficients in h of normal degrees 0 and 1 vanish identically on W graph; h degree',d,flush=True)
