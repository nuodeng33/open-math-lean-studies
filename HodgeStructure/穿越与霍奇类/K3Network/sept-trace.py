"""Exact Sym^7 tests. Multiplication in quartic Kummer tower, additive DFT over auxiliary prime."""
import runpy
from pathlib import Path
base=runpy.run_path(str(Path(__file__).with_name("quintic-trace.py")))
globals().update({n:base[n] for n in ("np","math","prime","primitive","primitiveD","conv","plus","norm","quo","cycl","rem","gcd","evaluate")})

def additive(A,B,p,r):
    q=p**r
    # Signed convolution modulo L. 2 |sum| <= 2q.
    L=next(x for x in range(2*q+1,max(400*p,5*q),p) if prime(x))
    u=primitiveD(p,L)
    assert L*L*p<2**63 and L*L<2**63
    def trans(a,w):
        M=np.array([[pow(w,i*j,L) for j in range(p)] for i in range(p)],dtype=np.int64)
        v=a
        for _ in range(r):
            v=((v.reshape((-1,p))@M)%L).T.copy().reshape(-1)
        return v
    X=trans(A,u)
    Y=trans(B,u)
    Z=trans(X*Y%L,pow(u,-1,L))
    h=Z*pow(q,-1,L)%L
    h[h>L//2]-=L
    return h

def buckets(p,r,d,w=7):
    assert 3<p<=43 and prime(p) and 1<=r<=4 and d>0 and not (p-1)%d
    q=p**r
    g=primitive(p)
    idx=np.zeros(p,dtype=np.int64)
    for j in range(p-1):idx[pow(g,j,p)]=j
    leg=1-2*(idx%2);leg[0]=0
    if r<4:rel=list(map(int,base["field"](p,r)))
    else:
        k=next(i for i in range(p) if leg[(i*i-g)%p]==-1)
        rel=[(k*k-g)%p,0,(-2*k)%p,0]
    def decomp(t):
        return [t//p**j%p for j in range(r)]
    def comp(t):
        return sum(p**j*u for j,u in enumerate(t))
    def prod(A,B):
        u=[0]*(2*r-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):u[i+j]+=a*b
        for i in range(r-2,-1,-1):
            for j in range(r):u[i+j]-=rel[j]*u[r+i]
        return [x%p for x in u[:r]]
    def low(A):
        a,b,c,e=A
        f,h=(a+k*c)%p,(b+k*e)%p
        x=(h*h+g*e*e)%p;y=2*h*e%p
        z=(f*f+g*c*c-k*x-g*y)%p
        t=(2*f*c-x-k*y)%p
        return z,t
    def nr(A):
        if r==1:return A[0]%p
        if r==2:return (A[0]**2-g*A[1]**2)%p
        if r==4:
            z,t=low(A)
            return (z*z-g*t*t)%p
        a,b,c=A;u,v,_=rel
        return (a*((a-c*v)**2+b*(b*v+c*u))+c*u*(b*(a-c*v)+c*(b*v+c*u))-b*u*(b*b-c*(a-c*v)))%p
    C=(-27*pow(4,-1,p))%p
    inv=np.array([0]+[pow(j,-1,p) for j in range(1,p)],dtype=np.int64)
    Nx=np.zeros(q,dtype=np.int64)
    W=np.zeros(q,dtype=np.int64)
    for i in range(0,q,50000):
        j=min(q,i+50000)
        X=decomp(np.arange(i,j,dtype=np.int64))
        Nx[i:j]=nr(X)
        Z=[u*C%p for u in X];Z[0]=(Z[0]+C)%p
        signs=leg[nr(Z)]
        val=prod(prod(X,X),X)
        if r==4:
            z,t=low(Z);l=inv[nr(Z)]
            h=prod([Z[0],-Z[1],Z[2],-Z[3]],[(z+k*t)*l%p,0,(-t*l)%p,0])
            h0=prod(Z,h)
            assert np.all(h0[0]==np.abs(signs)) and all(not a.any() for a in h0[1:])
            val=prod(val,h)
        else:
            power=q-2
            while power:
                if power&1:val=prod(val,Z)
                Z=prod(Z,Z);power>>=1
        np.add.at(W,comp([(-u)%p for u in val]),signs)
    eta=leg[Nx]
    assert eta[0]==0 and np.all(np.abs(eta[1:])==1) and eta.sum()==0
    assert W.sum()==0 and abs(W).sum()<q and abs(W).max()<=3
    a=-int(leg[-1])**r-additive(W,eta,p,r)
    assert (a*a).max()<=4*q and a[0]==0 and a[1]==int(leg[-2])**r
    a[1]=0
    m=math.isqrt(4*q)
    width=2*m+1
    hist=np.bincount((idx[Nx]%d)*width+m+a,minlength=d*width).reshape((d,width))
    sym=[]
    for x in range(-m,m+1):
        c,b=1,x
        for _ in range(w-1):c,b=b,x*b-q*c
        sym.append(b)
    out=[-sum(int(k)*s for k,s in zip(h,sym)) for h in hist]
    out[0]-=int(leg[-2])**r
    if d==2:
        # v=0 good model y^2=x^3+C over v=z^6. Only exponent 3 mod 6.
        if p%6==5:
            if r%2==0:
                out[0]-=2*((w+3)//6)*(-p)**(r*w//2)
        else:
            u=-sum(int(leg[(x**3+C)%p]) for x in range(p))
            for j in range((w+1)//2):
                if (w-2*j)%6!=3:continue
                b,c=2,u
                for _ in range((w-2*j)*r):b,c=c,u*c-p*b
                out[0]-=q**j*b
    return out

def elementary(t,d):
    # Newton in integral group ring, indexed by character of finite field norm.
    e=[[1]]
    for j in range(1,len(t)+1):
        z=[0]*d
        for i in range(1,j+1):
            for k,x in enumerate(conv(e[j-i],t[i-1])):
                z[k%d]+=(-1)**(i-1)*x
        assert all(x%j==0 for x in z)
        e.append([x//j for x in z])
    return e

def star(t,d):
    z=[0]*d
    for k,x in enumerate(t):z[-k%d]+=x
    return z

def numerator(t,d,p):
    e=elementary(t,d)
    P=cycl(d)
    def mul(a,b):return quo(conv(a,b),P)[1]
    A=quo(star(e[3],d),P)[1]
    R=[mul(A,x) for x in e[:4]]+[mul([x*p**(8*j) for x in e[4]],star(e[3-j],d)) for j in range(4)]
    return [[(-1)**i*x for x in v] for i,v in enumerate(R)]

def adjdisc(R,d):
    P=cycl(d)
    def mul(a,b):return quo(conv(a,b),P)[1]
    H=[[v*(7-j) for v in R[j]] for j in range(7)]
    cur={0:[1]}
    for row in range(13):
        nets={}
        for cols,prod in cur.items():
            for j,e in enumerate(R if row<6 else H):
                pos=j+(row if row<6 else row-6)
                if cols>>pos&1:continue
                par=(cols>>pos).bit_count()&1
                key=cols|(1<<pos)
                nets[key]=plus(nets.get(key,[0]),mul(prod, [-x for x in e] if par else e))
        cur=nets
    num=norm(cur[8191],P);den=norm(R[0],P)**13
    assert num%den==0
    return num//den

def irred(h,l):
    if h[0]%l==0 or h[-1]%l==0:return False
    for r in (2,3):
        x=[0,1];k=l**r;z=[1]
        while k:
            if k&1:z=rem(conv(z,x),h,l)
            x=rem(conv(x,x),h,l)
            k>>=1
        if len(gcd(h,rem(plus(z,[0,l-1]),h,l),l))!=1:return False
    return True

def separate(R,d,l):
    u=primitiveD(d,l)
    vals=set()
    for j in range(1,d):
        if math.gcd(j,d)!=1:continue
        z=pow(u,j,l)
        a,b,c=[evaluate(z,l,R[k]) for k in (0,1,7)]
        if not a or not c:return False
        vals.add(pow(b,7,l)*pow(a**6*c,-1,l)%l)
    return len(vals)==len(cycl(d))-1

def val(a):
    return (abs(a)&-abs(a)).bit_length()-1 if a else 1000
def cls(a):
    return (a>>val(a))%8*(2**(val(a)%2))
def tracepoly(d,p,t):
    e=[1]
    m=3 if d==1 else 2
    t=t[:m+1]
    Q=p**4
    for j in range(1,m+2):
        n=sum(((-1)**(k-1))*e[j-k]*sum(a*(-1)**i for i,a in enumerate(t[k-1])) for k in range(1,j+1))
        assert n%j==0;e.append(n//j)
    assert abs(e[m+1])==Q*abs(e[m])
    assert e[m]
    s=e[m+1]//e[m]
    u=e[1]-s;v=e[2]-u*s
    if m==2:P=[v-2*Q**2,-u,1]
    else:
        z=e[3]-v*s
        P=[-z+2*Q**2*u,v-3*Q**2,-u,1]
    H=math.prod(sum(a*t**j for j,a in enumerate(P)) for t in [-2*Q,2*Q])
    return P,Q,H,s

def powers(P,Q,l,M):
    m=len(P)-1
    h=[0]*(2*m+1)
    for j,a in enumerate(P):
        for k in range(j+1):
            h[m-j+2*k]+=a*math.comb(j,k)*Q**(2*(j-k))
    x=[0,1];t=M;z=[1]
    while t:
        if t%2:z=rem(conv(z,x),h,l)
        t//=2;x=rem(conv(x,x),h,l)
    A=[];r=[1]
    for j in range(2*m):
        A.append(r+[0]*(2*m-len(r)))
        r=rem(conv(r,z),h,l)
    for j in range(2*m):
        for k in range(j,2*m):
            if A[k][j]%l:
                A[k],A[j]=A[j],A[k]
                break
        else:return False
        for k in range(j+1,2*m):
            x=A[k][j]*pow(A[j][j],-1,l)%l
            A[k]=[(a-x*b)%l for a,b in zip(A[k],A[j])]
    return True


def verify():
    M=math.lcm(*range(1,1801))
    for d,p,l in ((1,5,67),(1,7,79),(2,5,101),(2,7,101)):
        t=[buckets(p,r,d) for r in range(1,6-d)]
        P,Q,H,s=tracepoly(d,p,t)
        assert prime(l) and powers(P,Q,l,M)
        print('axis',d,p,P,Q,H,s,cls(H),t)
        if d==2:
            assert cls(P[1]**2-4*P[0])!=1 and cls(H)!=1
            continue
        for x in ((2158,2404,4850) if p==5 else (1794,)):
            a=sum(v*x**j for j,v in enumerate(P))
            b=sum(v*j*x**(j-1) for j,v in enumerate(P) if j)
            z=x*x-4*Q**2
            assert val(a)>2*val(b) and val(a)-val(b)>=13
            assert val(z)<=10
            y=P[2]+x
            D=y*y-4*(P[1]+y*x)
            print(x,val(a),val(b),val(z),cls(z),val(D),cls(D))
    for d,p,m,k in ((3,7,73,13),(7,29,421,43),(8,17,41,41),(10,11,71,31),
                    (12,13,181,61),(15,31,1471,61),(18,19,73,37),
                    (20,41,181,61),(42,43,673,127)):
        t=[buckets(p,r,d) for r in range(1,5)]
        P=cycl(d)
        R=numerator(t,d,p)
        assert norm(t[0],P)%p**(4*(len(P)-1))!=0
        assert all(prime(l) and l!=p and l%d==1 for l in (m,k))
        z=primitiveD(d,m)
        h=[evaluate(z,m,v) for v in R[::-1]]
        assert irred(h,m) and separate(R,d,k)
        q=adjdisc(R,d)
        n=math.isqrt(q)
        assert n>0 and n*n==q
        for j in (2,3,5,7):
            if (6*d)%j:continue
            while n%j==0:n//=j
        assert math.gcd(n,6*d)==1 and n!=math.isqrt(n)**2
        print('orbit',d,p,m,k,'; degree 7',z,h,'; norm digits',len(str(n)))

if __name__=='__main__':
    if not __debug__:raise RuntimeError("asserts required")
    verify()
