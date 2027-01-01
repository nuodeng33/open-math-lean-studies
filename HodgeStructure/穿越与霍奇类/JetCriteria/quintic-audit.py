"""Independent genus-five plane check by quartic gcd, no third-party modules."""
from itertools import product

def rem3(f, g):
    r=list(f)
    while len(r)>=len(g):
        t=r[-1]
        for i,x in enumerate(reversed(g)):
            r[~i]=(r[~i]-t*x)%3
        r.pop()
    return any(r)

def field(n):
    q=3**n
    mons=lambda m:(t+(1,) for t in product(range(3),repeat=m) if t[0])
    f=next(f for f in mons(n)
           if all(rem3(f,g) for m in range(1,n//2+1) for g in mons(m)))
    def enc(v):return sum((x%3)*3**j for j,x in enumerate(v))
    vals=range(q)
    digits=[[v//3**i%3 for i in range(n)] for v in vals]
    add=[[enc(x+y for x,y in zip(v,w)) for v in digits] for w in digits]
    byT=[enc(x-f[j]*v[-1] for j,x in enumerate([0]+v[:-1])) for v in digits]
    neg=[add[v][v] for v in vals]
    def row(v):
        factors=[]
        for _ in range(n):
            factors.append((0,v,neg[v]))
            v=byT[v]
        out=[]
        for w in digits:
            d=0
            for i,c in enumerate(w):d=add[d][factors[i][c]]
            out.append(d)
        return out
    mul=[row(i) for i in vals]
    inv=[0]+[r.index(1) for r in mul[1:]]
    return q,add,neg,mul,inv

def count(n):
    q,add,neg,mul,inv=field(n)
    def trim(P):
        while P and not P[-1]:P.pop()
        return P
    def rem(P,Q):
        P=P[:]
        while len(P)>=len(Q):
            c=neg[mul[P[-1]][inv[Q[-1]]]]
            for j,t in enumerate(reversed(Q)):P[~j]=add[P[~j]][mul[c][t]]
            trim(P)
        return P
    def prod(P,Q):
        R=[0]*(len(P)+len(Q))
        for i,x in enumerate(P):
            for j,y in enumerate(Q):
                R[i+j]=add[R[i+j]][mul[x][y]]
        return trim(R)
    def roots(P):
        Y=[0,1]
        for _ in range(n):
            Y=rem(prod(Y,prod(Y,Y)),P)
        Y+= [0,0]
        Y[1]=add[Y[1]][2]
        trim(Y)
        while Y:P,Y=Y,rem(P,Y)
        return len(P)-1
    total=2  # X=0 gives Z^4 (Y+Z)=0
    for z in range(q):
        a=mul[z][z]
        b=neg[mul[a][a]]
        total+=roots([add[z][add[b][mul[b][z]]],add[b][add[1][add[a][z]]],
                      add[a][add[2][neg[z]]],add[z][2],2])
    return total


def fixed_dimensions(p, poly):
    n=len(poly)-1
    q=poly[::-1]
    def xmul(v):
        return [(a-v[-1]*b)%p for a,b in zip([0]+v[:-1],q)]
    def rank(A):
        r=0
        for i in range(n):
            v=next((j for j in range(r,n) if A[j][i]%p),None)
            if v is None:continue
            A[r],A[v]=A[v],A[r]
            b=pow(A[r][i],-1,p)
            for j in range(r+1,n):
                t=A[j][i]*b%p
                A[j]=[(x-t*y)%p for x,y in zip(A[j],A[r])]
            r+=1
        return r
    I=[[int(i==j) for j in range(n)] for i in range(n)]
    v=I[0]
    frob=[]
    for _ in range(n):
        frob.append(v)
        for _ in range(p):v=xmul(v)
    assert rank([x[:] for x in frob])==n
    R=I[:];dims=[]
    for d in range(1,n+1):
        R=[[sum(a*b for a,b in zip(row,col))%p for col in zip(*frob)] for row in R]
        dims.append(n-rank([[(x-y)%p for x,y in zip(r,b)] for r,b in zip(R,I)]))
    return dims

def main():
    if not __debug__:raise SystemExit('Need assertions')
    N=[count(n) for n in range(1,7)]
    assert N==[4,4,22,64,224,784]
    print('Quartic gcd over F3 extension fields:',N)
    # Recheck six power sums via characteristic polynomial recurrence.
    poly=[1,0,-3,-2,0,2,20,6,0,-54,-243,0,729]
    S=[12]
    for k in range(1,7):
        S.append(-sum(poly[j]*S[k-j] for j in range(1,k))-k*poly[k])
        assert N[k-1]==3**k+1-S[k]
    assert all(poly[12-k]==3**(6-k)*poly[k] for k in range(7))
    print('Power sums:',S[1:])

    from math import gcd
    Q=[1,0,-21,-2,117,20,-88]
    for p,A,B in [(17,[6],[6,6]),(29,[1,5],[2,10]),(37,[1,2,3],[1,1,3,3,4])]:
        for f,type_ in [(Q,A),(poly,B)]:
            dims=fixed_dimensions(p,f)
            assert dims==[sum(gcd(d,k) for d in type_) for k in range(1,len(f))]
            print('Auxiliary prime, degrees, fixed dimensions:',p,type_,dims)

if __name__=='__main__':
    main()
