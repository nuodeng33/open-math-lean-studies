"""Independent check of the quintic trace buckets via prime-length finite Fourier sums."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
from pathlib import Path
from math import gcd, isqrt
import numpy as np

def isprime(n):
    return n>=2 and all(n%j for j in range(2,isqrt(n)+1))
def generator(p):
    return next(g for g in range(2,p) if len({pow(g,j,p) for j in range(p-1)})==p-1)

def sumtable(p,a,A,B):
    q=p**a
    m=next(1+i*p for i in range(6*q//p+1,6*q//p+1000) if isprime(1+i*p))
    assert p*m**2 < 2**62
    z=next(pow(k,(m-1)//p,m) for k in range(2,m) if pow(k,(m-1)//p,m)!=1)
    def fft(t,sign):
        u=np.array([[pow(z,sign*i*j,m) for j in range(p)] for i in range(p)],dtype=np.int64)
        x=t.reshape([p]*a)
        for j in range(a):
            y=np.swapaxes(x,j,0)
            yy=(u@y.reshape(p,-1))%m
            x=np.swapaxes(yy.reshape(y.shape),j,0)
        return x.ravel()
    vals=fft(fft(A,1)*fft(B,1)%m,-1)*pow(q,-1,m)%m
    vals[vals>m//2]-=m
    return vals

def raw(p,a,d):
    assert a in (1,2,3) and isprime(p) and 3<p<=43 and (p-1)%d==0
    q=p**a
    tail=0 if a==1 else next(b for b in range(1,p)
                if not any((x**a+x**(a-1)+b)%p==0 for x in range(p)))

    def mul(X,Y):
        A=np.array([X//p**j%p for j in range(a)])
        B=np.array([Y//p**j%p for j in range(a)])
        c=[sum(A[i]*B[j-i] for i in range(a) if 0<=j-i<a)
              for j in range(2*a-1)]
        for j in range(2*a-2,a-1,-1):
            c[j-1]=c[j-1]-c[j]
            c[j-a]=c[j-a]-tail*c[j]
        return sum(c[j]%p*p**j for j in range(a))
    def power(X,ex):
        y=1
        while ex>0:
            if ex%2:y=mul(X,y)
            X=mul(X,X)
            ex//=2
        return y
    x=np.arange(q,dtype=np.int64)
    norms=power(x,(q-1)//(p-1))
    assert np.max(norms)<p and all(norms[1:])
    g=generator(p)
    lookup=np.zeros(p,dtype=np.int64)
    for j in range(p-1): lookup[pow(g,j,p)]=j
    logs=lookup[norms]
    qr=1-2*(logs%2);qr[0]=0
    u=x-x%p+(x+1)%p
    c=mul(27*pow(4,-1,p)%p,u)
    v=mul(power(x,3),power(c,q-2))
    w=np.zeros(q,dtype=np.int64)
    C=sum((-(c//p**j))%p*p**j for j in range(a))

    np.add.at(w,v,qr[C])
    assert max(abs(w))<=3
    ans=-sumtable(p,a,w,qr)-qr[p-1]
    assert np.max(ans*ans)<=4*q and ans[1]==qr[p-2]
    t=np.zeros(d,dtype=np.int64)
    ans[0]=ans[1]=0
    np.add.at(t,logs%d,-(ans**5-4*q*ans**3+3*q*q*ans))
    t[0]-=qr[p-2]
    return list(map(int,t))

if __name__=='__main__':
    if not __debug__:raise ValueError('asserts required')
    import sys,runpy
    loc=Path(__file__).resolve().parent.parent/'K3Network'/'quintic-trace.py'
    if '--peer' in sys.argv:loc=Path(sys.argv[sys.argv.index('--peer')+1])
    peer=runpy.run_path(str(loc)) if '--compare' in sys.argv else None
    for d,p in [(3,7),(7,29),(8,17),(10,11),(12,13),(15,31),(18,19),(20,41),(42,43)]:
        A=[raw(p,a,d) for a in (1,2,3)]
        if peer:
            for a,t in zip([1,2,3],A):assert peer['traces'](p,a,d)==t
        print(d,p,[sum(l) for l in A],flush=True)
    if peer:peer['verify']()
