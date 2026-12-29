"""Five-dimensional blocks after descending the two binary derivatives."""
from fractions import Fraction as Q
from functools import lru_cache
if not __debug__:
    raise SystemExit("Run without -O.")

def blocks(k,mu,L):
    d=6*k
    a=2*k-1
    basis=[(p,q) for p in range(5) for q in range(5)]
    def lin(*terms):
        return tuple(sum(r*v[i] for r,v in terms) for i in range(25))
    @lru_cache(None)
    def pair(i,j):
        assert i>=0 and j>=0 and i+j<=d
        if max(i,j)<=4: return tuple(Q((i,j)==u) for u in basis)
        c=Q(5,d+1-i-j)
        def B(i,j,axis):
            l=(i,j)[axis]
            t=pair(i,j)
            if not l: return lin((-1,t))
            shift=pair(i-1,j+1) if not axis else pair(i+1,j-1)
            return lin((c*l-1,t),(c*l,shift))
        if i==0:
            return lin((Q(1,mu),B(0,j-5,0)),(Q(-5,mu),pair(4,j-4)))
        if j==0:
            return lin((1,B(i-5,0,1)),(-5*mu,pair(i-4,4)))
        if i>=5:
            b,c0=i-5,j-1
        else:
            b,c0=i-1,j-5
        A1,A2=B(b+1,c0,0),B(b,c0+1,1)
        X=lin((Q(5,24),A1),(Q(-1,24),A2))
        Y=lin((Q(-1,24*mu),A1),(Q(5,24*mu),A2))
        if i>=5: return X
        return Y
    # All original derivative relations must vanish, including the overlaps.
    for i in range(d-4):
        for j in range(d-4-i):
            for xy in range(2):
                I,J=(j,i) if xy else (i,j)
                u,v=(mu,1) if xy else (1,mu)
                def q(x,y):
                    return pair(y,x) if xy else pair(x,y)
                expr=[(a-2*I,q(I,J)),((a-2*I)*v,q(I,J+5)),((5*a-2*I)*u,q(I+4,J+1))]
                if I: expr.append((-2*I,q(I-1,J+1)))
                assert not any(lin(*expr)),(i,j,xy)
    R={(0,0):1}
    for _ in range(k):
        H={}
        for (x,y),w in R.items():
            for (i,j),z in L.items():
                H[x+i,y+j]=H.get((x+i,y+j),0)+w*z
        R=H
    deg=d-sum(next(iter(R)))
    data=[]
    for t in range(5):
        ids=[ii for ii,(p,q) in enumerate(basis) if (p+q)%5==t]
        pk={}
        det=Q(1)
        labels=[]
        for m in range(deg+1):
            for j in range(m+1):
                i=m-j
                z=lin(*[(w,pair(x+i,y+j)) for (x,y),w in R.items()])
                u=[z[ii] for ii in ids]
                for a0,pivot in pk.items():
                    u=[b-u[a0]*h for b,h in zip(u,pivot)]
                if any(u):
                    n=next(i0 for i0,x in enumerate(u) if x)
                    det*=u[n]
                    pk[n]=[x/u[n] for x in u]
                    labels.append((i,j))
        assert len(pk) == 5 and all((i+j+k*sum(next(iter(L)))) % 5 == t for i,j in labels)
        data.append((t,len(pk),labels,abs(det)))
    return data

if __name__=='__main__':
    for k,mu,L in [(2,1,{(1,1):1}),(4,-16,{(3,1):1,(1,3):-4})]:
        for a in blocks(k,mu,L): print(k,a)
