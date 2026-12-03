"""First even and first odd coefficient of the sextic-dominant circuit.
All divisions use unit pivots. The six outputs are the true low remainders.
"""
from itertools import permutations


def angular(coords, modulus, inverse, *, divisors=False):
    S,G,t,w,r=coords
    def mod(a):return a%modulus
    half=inverse(2)
    def get(f,k):return f[k] if 0<=k<len(f) else 0
    def add(*fs):
        return [mod(sum(get(f,j) for f in fs)) for j in range(max(map(len,fs)))]
    def scale(a,f):return [mod(a*c) for c in f]
    def mul(f,g,n):
        return [mod(sum(x*get(g,k-i) for i,x in enumerate(f)
                        if 0<=k-i<len(g) and not(i%2 and (k-i)%2))) for k in range(n+1)]
    def high(c,e):
        Y=[1,0,0,e]+[0]*29
        y,wc,H,J=[1],[1],[1],[1]
        cc=mul(c,c,17)
        for j in range(1,18):
            def convolution(a,b):
                return sum(a[k]*b[j-k] for k in range(1,min(j+1,len(a)))
                           if not (k%2 and (j-k)%2))
            y.append(mod(Y[j]-convolution(c,y)))
            wc.append(mod(half*(y[j]-convolution(wc,wc))))
            H.append(mod(cc[j]-convolution(wc,H)))
            J.append(mod(get(c,j)-convolution(wc,J)))
        return wc,H,J
    def data(e,d):
        b=mod(1+e*inverse(4))
        C=[1,0,1,b,S,mod((5*b-e)*half),G,d,t]
        W,H,J=high(C,e)
        a2=mod(-W[14]-w*w*half*H[6])
        a1=mod(-W[15]-w*w*half*H[7])
        gap=mod(W[13]+5*w*w)
        phi=mod(W[17]+w*w*half*H[9]+a2*J[3]+a1*J[2])
        return gap,phi,C,W,H,a2,a1
    base=data(0,0)
    epart=data(1,0);dpart=data(0,1)
    a,b=mod(epart[0]-base[0]),mod(dpart[0]-base[0])
    c,d=mod(epart[1]-base[1]),mod(dpart[1]-base[1])
    det=mod(a*d-b*c)
    idet=inverse(det)
    e=mod((b*base[1]-d*base[0])*idet)
    dc=mod((c*base[0]-a*base[1])*idet)
    gap,phi,C,W,H,a2,a1=data(e,dc)
    m=add(W[:13][::-1],scale(w*w*half,H[:5][::-1]),[r])
    C=C[::-1];bb=C[5]
    u=add(scale(w,C),scale(mod(r*inverse(w)),[0,mod((e-3*bb)*half),mod(-3*half),0,1]),
          scale(inverse(w),[0,a1,a2]))
    D=add(m,u)
    def rem(f):
        f=f[:]
        for i in reversed(range(len(f)-12)):
            lead=f[12+i]
            for j in range(12):
                if not(i%2 and j%2):
                    f[i+j]=mod(f[i+j]-lead*D[j])
        return f[:12]
    Y=[0]*33;Y[32]=1;Y[29]=e
    n=rem(Y);g=rem(mul(C,u,16))
    correction=mod(-n[11]*inverse(mod(10*w)))
    if divisors:
        shift=mod(correction*half)
        return C,add(D,[shift]),add(m,scale(-1,u),[-shift]),e
    n=add(n,scale(correction,g))
    n=add(n,scale(-n[8],C))
    return [n[j] for j in (9,7,6,5,3)], [e,dc,det,n[10],gap,phi,g[11]]


def search(prime):
    import numpy as np
    p=prime
    if p not in (7,11,13,17,19,23,29,31):
        raise ValueError("Search uses the displayed small prime fields.")
    lookup=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    inv=lambda x:lookup[x%p]
    # The ninth and seventh rows are quadratic in r. On the open set where
    # their leading-term cancellation leaves a nonzero slope, solve for r.
    # This optional search uses at most four p^4 vector entries per prime.
    G,t,w=np.indices((p,p,p-1),dtype=np.int64).reshape(3,-1)
    w=w+1; found=[]
    for S in range(p):
        head=(S,G,t,w)
        f0,_=angular(head+(0,),p,inv)
        fp,_=angular(head+(1,),p,inv)
        fm,_=angular(head+(-1,),p,inv)
        a=[((fp[i]+fm[i])*inv(2)-f0[i])%p for i in (0,1)]
        b=[(fp[i]-a[i]-f0[i])%p for i in (0,1)]
        slope=(a[0]*b[1]-a[1]*b[0])%p
        r=(-(a[0]*f0[1]-a[1]*f0[0])*inv(slope))%p
        low,aux=angular(head+(r,),p,inv)
        E,_,pivot,ten,gap,phi,m11=aux
        ok=(slope!=0)&(E!=0)&(ten!=0)&(pivot!=0)&(gap==0)&(phi==0)&(m11==(10*w)%p)
        for a in low:
            ok&=(a==0)
        for i in np.flatnonzero(ok):
            row=tuple(map(int,(S,G[i],t[i],w[i],r[i])))
            found.append(row)
            print("candidate",p,row,flush=True)
    return found


def certificate():
    samples=[
        ((5,6,18,24,9), (22,3,27,25), 17,
         [[22,21,25,22,5],[22,10,5,22,8],[22,7,1,10,9],[8,9,15,19,4],[10,19,2,12,13]]),
        ((25,13,28,26,18), (25,11,14,10), 11,
         [[16,3,9,3,10],[21,19,5,14,12],[24,13,1,8,27],[0,23,28,19,24],[7,7,13,7,0]]),
    ]
    p=29
    for x,expected,det,expected_matrix in samples:
        mod=p*p
        inv=lambda a:pow(int(a),-1,mod)
        f,aux=angular(x,mod,inv)
        assert all(a%p==0 for a in f)
        E,dc,pivot,ten,gap,phi,g11=aux
        assert tuple(int(a)%p for a in aux[:4])==expected
        assert gap==phi==0 and g11==10*x[3]%mod
        jac=[[] for _ in range(5)]
        for j in range(5):
            xx=list(x);xx[j]+=p
            ff,_=angular(xx,mod,inv)
            for row,a,b in zip(jac,ff,f):
                assert (a-b)%p==0
                row.append(((a-b)//p)%p)
        assert jac==expected_matrix
        value=0
        for perm in permutations(range(5)):
            sign=(-1)**sum(perm[i]>perm[j] for i in range(5) for j in range(i+1,5))
            v=sign
            for i,j in enumerate(perm):
                v*=jac[i][j]
            value+=v
        assert value%p==det
        print("mod 29:",x,"high pivot",pivot%p,"tenth residual",ten%p,"Jacobian determinant",det)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search",type=int,help="optional small-field discovery; the default replays the two fixed witnesses")
    args=parser.parse_args()
    if args.search is not None:
        search(args.search)
    else:
        certificate()
