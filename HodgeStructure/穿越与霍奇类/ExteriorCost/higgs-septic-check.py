"""Independent check of the septic trace buckets via prime-length finite Fourier sums."""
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

def field_const(a,p):
    if a==1:return 0
    for t in range(1,p):
        if any((x**a+x**(a-1)+t)%p==0 for x in range(p)):continue
        if a==4:
            # Exclude a quadratic factor by recurrence in F_p[X]/(X^2+bX+c).
            def divides(b,c):
                k,l=1,0
                for i in range(3):k,l=-l*c,k-l*b
                return (k-l*c+t)%p==0 and (k-l*b+l)%p==0
            if any(divides(b,c) for b in range(p) for c in range(1,p)):continue
        return t
    raise ValueError('no model')

def raw(p,a,d):
    assert a in [1,2,3,4] and (p-1)%d==0 and 3<p<=43 and isprime(p)
    q=p**a
    tail=field_const(a,p)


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

    g=generator(p)
    lookup=np.zeros(p,dtype=np.int64)
    for j in range(p-1):lookup[pow(g,j,p)]=j
    logs=np.zeros(q,dtype=np.int64)
    w=np.zeros(q,dtype=np.int64)
    for a0 in range(0,q,100000):
        x=np.arange(a0,min(q,a0+100000),dtype=np.int64)
        nn=power(x,(q-1)//(p-1))
        assert np.max(nn)<p and np.count_nonzero(nn)==np.count_nonzero(x)
        logs[x]=lookup[nn]
    qr=1-2*(logs%2);qr[0]=0
    for a0 in range(0,q,100000):
        x=np.arange(a0,min(q,a0+100000),dtype=np.int64)
        u=x-x%p+(x+1)%p
        c=mul(27*pow(4,-1,p)%p,u)
        v=mul(power(x,3),power(c,q-2))
        C=sum((-(c//p**j)%p)*p**j for j in range(a))
        np.add.at(w,v,qr[C])
    assert np.max(abs(w))<=3
    ans=-sumtable(p,a,w,qr)-qr[p-1]
    assert np.max(ans*ans)<=4*q and ans[1]==qr[p-2]
    ans[0]=ans[1]=0
    R=isqrt(4*q)
    h=np.bincount((logs%d)*(2*R+1)+R+ans,minlength=d*(2*R+1)).reshape(d,2*R+1)
    terms=[b**7-6*q*b**5+10*q*q*b**3-4*q**3*b for b in range(-R,R+1)]
    result=[-sum(int(e)*v for e,v in zip(row,terms)) for row in h]
    result[0]-=int(qr[p-2])

    if d==2:
        C=-27*pow(4,-1,p)%p
        if p%6==1:
            ell=lambda n: 0 if not n%p else 1 if pow(n,(p-1)//2,p)==1 else -1
            b=-sum(ell(x**3+C) for x in range(p))
            t,u=2,b
            for j in range(a):t,u=u,b*u-p*t
            result[0]-=q**2*(t**3-3*q*t)
        elif a%2==0:result[0]-=2*(-p)**(7*a//2)
    return result

if __name__=='__main__':
    if not __debug__:raise ValueError('asserts required')
    import sys,runpy
    loc=Path(__file__).resolve().parent.parent/'K3Network'/'sept-trace.py'
    if '--peer' in sys.argv:loc=Path(sys.argv[sys.argv.index('--peer')+1])
    peer=runpy.run_path(str(loc)) if '--compare' in sys.argv else None
    for d in [1,2,3,7,8,10,12,15,18,20,42]:
        ps=[5,7] if d<3 else [next(p for p in range(5,44) if isprime(p) and (p-1)%d==0)]
        for p in ps:
            A=[raw(p,a,d) for a in [1,2,3,4]]
            if peer:
                for a,t in zip([1,2,3,4],A):assert peer['buckets'](p,a,d)==t,(d,p,a,t)
            print(d,p,[row[0] for row in A],flush=True)
