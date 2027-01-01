"""Direct additive convolution for the D3 finite field trace, over F_p or F_{p^2}."""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key]="1"
import math
import numpy as np

def ls(x,p):
    a=pow(x%p,(p-1)//2,p)
    return -1 if a==p-1 else a
def gen(p):
    return next(x for x in range(2,p) if all(pow(x,i,p)!=1 for i in range(1,p-1)))
def rec(p,d,f):
    n=next(k for k in range(2,p) if ls(k,p)<0)
    q=p**f
    def mul(a,b):
        x,y=a%p,a//p;z,w=b%p,b//p
        return (x*z+n*y*w)%p+p*((x*w+y*z)%p)
    def norm(a):
        if f==1:return a
        return ((a%p)**2-n*(a//p)**2)%p
    def inv(a):
        if f==1: return pow(a,-1,p)
        return mul(a%p+p*((-(a//p))%p),pow(norm(a),-1,p))
    l=np.array([ls(norm(z),p) for z in range(q)],dtype=np.int64).reshape(q//p,p)
    tab=np.zeros(q,dtype=np.int64)
    C=-27*pow(4,-1,p)%p
    for x in range(q):
        if x==p-1:continue
        y=mul(C,(x+1)%p+p*(x//p))
        assert mul(y,inv(y))==1
        r=mul(mul(x,x),mul(x,inv(y)))
        tab[r]+=ls(norm(y),p)
    vals=np.full_like(l,-ls(norm(p-1),p))
    for r,x in enumerate(tab):
        if x:
            vals-=x*np.roll(l,(-(r//p),-(r%p)),(0,1))
    g=gen(p);log={pow(g,i,p):i%d for i in range(p-1)}
    out=[0]*d
    for y,a in enumerate(vals.flat):
        if y==0:continue
        if y==1:
            assert a==ls(-2,p)**f
            out[0]-=int(a)
        else:
            assert a*a<=4*q
            out[log[norm(y)]]-=int(a**3-2*q*a)
    return out
rows=[[3,7],[7,43],[8,17],[10,11],[12,13],[15,61],[18,19],[20,61],[42,127]]
if __name__=="__main__":
    import sys,runpy
    from pathlib import Path
    if not __debug__: raise ValueError('asserts required')
    loc=Path(__file__).resolve().parent.parent/'K3Network'/'cube-tate.py'
    if '--peer' in sys.argv:loc=Path(sys.argv[sys.argv.index('--peer')+1])
    peer=runpy.run_path(str(loc)) if '--compare' in sys.argv else None
    for d,p in rows:
        A,B=[rec(p,d,h) for h in [1,2]]
        if peer: assert [A,B]==peer['coeffs'](p,d)
        print(d,p,sum(A),sum(B),flush=True)
    if peer:peer["verify"]()
