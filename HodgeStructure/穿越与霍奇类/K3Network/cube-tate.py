"""Fixed odd symmetric cubics at a split prime. Integer and cyclotomic arithmetic."""
import math
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
D=(3,7,8,10,12,15,18,20,42)

def prime(n):
    return n>=2 and all(n%r for r in range(2,math.isqrt(n)+1))

def primitive(p):
    return next(g for g in range(2,p) if len({pow(g,i,p) for i in range(p-1)})==p-1)

def coeffs(p,d):
    assert p>3 and prime(p) and (p-1)%d==0
    g=primitive(p)
    ind=[-1]*p
    for i in range(p-1): ind[pow(g,i,p)]=i
    qr=np.zeros(p,dtype=np.int64)
    for k in range(1,p): qr[k]=1 if ind[k]%2==0 else -1
    out=[]
    for a in (1,2):
        q=p**a
        x=np.arange(q,dtype=np.int64)
        u=x%p; w=x//p
        h=(u**3+3*g*u*w*w)%p
        k=(3*u*u*w+g*w**3)%p
        C=-27*pow(4,-1,p)%p
        t=[0]*d
        for v in range(1,q):
            j=v%p; l=v//p
            J=ind[(j*j-g*l*l)%p] if a==2 else ind[j]
            if v==1:
                z=int(qr[-2])**a
            else:
                y=h+C*(j*(u+1)+g*l*w)
                if a==1: N=y
                else:
                    Y=k+C*(j*w+l*(u+1))
                    N=(y%p)**2-g*(Y%p)**2
                b=-int(qr[N%p].sum())
                assert b*b<=4*q
                z=b**3-2*q*b
            t[J%d]-=z
        out.append(t)
    return out

def ec(p,d):
    a,b=coeffs(p,d)
    c=[sum(a[j]*a[(i-j)%d] for j in range(d))-b[i] for i in range(d)]
    assert all(z%2==0 for z in c)
    return a,[z//2 for z in c]

def evaluate(z,l,t):
    return sum(t[i]*pow(z,i,l) for i in range(len(t)))%l

def first(d):
    return next(n for n in range(5,1000) if prime(n) and n%d==1)

def trim(v):
    w=list(v)
    while len(w)>1 and w[-1]==0:w.pop()
    return w
def quo(a,b):
    a=trim(a); b=trim(b); assert b[-1]==1
    q=[0]*max(1,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b); c=a[-1]
        q[i]=c
        for j,y in enumerate(b): a[i+j]-=c*y
        a.pop()
    return trim(q),trim(a)
def cycl(d):
    ans=[-1]+[0]*(d-1)+[1]
    for i in range(1,d):
        if d%i==0:
            ans,x=quo(ans,cycl(i));assert not any(x)
    return ans
def norm(a,P):
    n=len(P)-1
    b=[(quo([0]*i+list(a),P)[1]+[0]*n)[:n] for i in range(n)]
    s=1
    for j in range(n):
        for i in range(j,n):
            if b[i][j]: break
        else:return 0
        if i!=j: b[j],b[i]=b[i],b[j];s=-s
        if j==n-1: return s*b[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                z=b[i][k]*b[j][j]-b[i][j]*b[j][k]
                c=b[j-1][j-1] if j else 1
                assert z%c==0
                b[i][k]=z//c

def conv(*A):
    a=[1]
    for b in A:
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]+=x*y
        a=c
    return a
def plus(*A):
    w=[0]*max(len(y) for y in A)
    for b in A:
        for i,x in enumerate(b):w[i]+=x
    return w
def discn(A,B,p):
    C=[A[0]]+A[:0:-1]
    return plus(conv(A,A,B,B,C,C),conv([-4],B,B,B,C,C),conv([-4*p**4],A,A,A,B,C),
                conv([-27*p**8],B,B),conv([18*p**4],A,B,B,C))

# Rows: d, p counting prime, m split irreducibility check,
# q ramification prime, k separability of A^3 / C under all embeddings.
rows=[[3,7,31,41,13],[7,43,29,55579,29],[8,17,73,7,41],[10,11,41,190709,61],[12,13,37,21863,37],[15,61,31,89,31],[18,19,37,53,37],[20,61,521,12979,41],[42,127,463,41,211]]

def verify():
    for d,p,m,q,k in rows:
        assert all(prime(n) for n in (p,m,q,k))
        assert m%d==p%d==k%d==1 and q%d==d-1
        assert (6*d*p)%q and m!=p and k!=p and 3<p<=127
        A,B=ec(p,d)
        P=cycl(d)
        assert len(P)-1==sum(math.gcd(i,d)==1 for i in range(d))
        N=norm(A,P); dis=norm(discn(A,B,p),P)
        assert N%p**(2*(len(P)-1))
        assert N%q and dis%(q*q)==0 and dis%(q**3)
        r=pow(primitive(m),(m-1)//d,m)
        a,b,u=evaluate(r,m,A),evaluate(r,m,B),evaluate(pow(r,-1,m),m,A)
        c=b*pow(u,-1,m)*pow(p,4,m)%m
        assert not any((x**3-a*x*x+b*x-c)%m==0 for x in range(m))

        z=pow(primitive(k),(k-1)//d,k)
        scales=set()
        for j in range(d):
            if math.gcd(j,d)!=1:continue
            t=pow(z,j,k)
            v=evaluate(t,k,A)
            w=evaluate(pow(t,-1,k),k,A)
            scales.add(v**3*w*pow(evaluate(t,k,B),-1,k)%k)
        assert len(scales)==len(P)-1
        print(d,p,m,q,k,'; split',r,(a,b,c),'; disc/q^2',dis//(q*q)%q,
              '; conjugates',sorted(scales),flush=True)

if __name__=="__main__":
    if not __debug__: raise ValueError("asserts required")
    verify()
