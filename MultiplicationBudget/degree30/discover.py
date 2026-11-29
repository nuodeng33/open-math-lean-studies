import sys,os
from pathlib import Path

import numpy as np
from scipy.linalg import qr
from scipy.optimize import least_squares

def allcharts():
 def rec(ds,ops):
  if len(ops)==6:
   if ds[-1]==30: yield tuple(ds),tuple(ops)
   return
  for i in range(1,len(ds)):
   for j in range(i,len(ds)):
    v=ds[i]+ds[j]
    if ds[-1] < v <=30 and v*2**(5-len(ops))>=30:
     yield from rec(ds+[v],ops+[(i,j)])
 yield from rec([0,1],[])

def mul(a,b):
 n=a.shape[0]; m=b.shape[0]
 c=np.zeros((n+m-1,a.shape[1]),dtype=a.dtype)
 for i in range(min(n,m)):
  if n<=m: c[i:i+m] += a[i]*b
  else: c[i:i+n] += b[i]*a
 return c

def make(ds,ops):
 size=sum(i+j-2 for i,j in ops)
 ids=[i for i in range(31) if i not in ds]
 def forward(x,grad=True):
  # Complex-step derivatives for all directions simultaneously, at the same real base.
  X=x[:,None].astype(complex) + (1j*1e-22*np.eye(size) if grad else 0)
  bat=X.shape[1]
  pol=[np.ones((1,bat),complex),np.vstack([np.zeros(bat),np.ones(bat)]).astype(complex)]
  s=0
  for i,j in ops:
   fs=[]
   for t in [i,j]:
    f=pol[t].copy()
    for k in range(1,t):
     f[:ds[k]+1]+=X[s]*pol[k];s+=1
    fs.append(f)
   pol.append(mul(*fs))
  delta=pol[-1].copy()
  for t in reversed(range(len(ds)-1)):
   delta[:ds[t]+1] -= delta[ds[t]].copy()*pol[t]
  out=delta[ids]
  return (out[:,0].real,out.imag/1e-22) if grad else out[:,0].real
 return size,ids,forward

if __name__=='__main__':
 seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
 rng=np.random.default_rng(seed)
 for ds,ops in allcharts():
  size,ids,F=make(ds,ops);m=len(ids)
  x=rng.normal(size=size)
  f,J=F(x)
  rank=np.linalg.matrix_rank(J)
  print('chart',ds,ops,'dimensions',size,m,'rank',rank,flush=True)
  if rank<m: continue
  for trial in range(4):
   start=rng.uniform(-1.25,1.25,size)
   f0,J0=F(start)
   cols=qr(J0,pivoting=True,mode='economic')[2][:m]
   free=np.setdiff1d(np.arange(size),cols)
   p=start.copy(); last=[None,None,None]
   def fj(v):
    if last[0] is None or not np.array_equal(v,last[0]):
     p[cols]=v
     last[:] = [v.copy(),*F(p)]
    return last[1],last[2][:,cols]
   result=least_squares(lambda w:fj(w)[0],start[cols],jac=lambda w:fj(w)[1],max_nfev=220,xtol=1e-13,ftol=1e-13,gtol=1e-13)
   p[cols]=result.x
   f,J=F(p); ev=np.linalg.svd(J,compute_uv=False)
   print('try',trial,'e',max(abs(f)),'smin',ev[-1],'smax',ev[0], 'norm',max(abs(p)),flush=True)
   if max(abs(f))<1e-7 and ev[-1]>2e-6:
    import json
    outfile=Path(sys.argv[2]) if len(sys.argv)>2 else Path('candidate-'+str(seed)+'.json')
    outfile.write_text(json.dumps(dict(ds=ds,ops=ops,params=p.tolist(),error=max(abs(f)),smin=ev[-1])))
    print('candidate',outfile,flush=True);sys.exit(0)
