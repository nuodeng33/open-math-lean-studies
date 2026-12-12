"""Two square-zero directions over a monic quadratic/cubic pair. Lists low first."""


def at(a,i):
    return a[i] if 0<=i<len(a) else 0

def add(*args):
    return [sum(at(a,i) for a in args) for i in range(max(map(len,args)))]

def mul(a,b):
    ans=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            ans[i+j]+=v*w
    return ans

def scale(a,k): return [v*k for v in a]

def div(a,b):
    assert b[-1]==1
    res=a[:]; q=[0]*(len(a)-len(b)+1)
    while len(res)>=len(b):
        x=res[-1]
        i=len(res)-len(b)
        for j,v in enumerate(b):
            res[i+j]-=v*x
        q[i]=x; res.pop()
    return q,res

def coeffs(xs):
    k,c,t,r,p,al,u0,u1,v0,v1,be,r0,r1=xs[:13]
    C,D=[k,c,1],[t,r,p,1]
    U,V,R=[u0,u1],[v0,v1],[r0,r1]
    return C,D,al,U,V,be,R

def one(g):
    x,j,m,n,f,u,v,q=g
    return [j,x],[f,n,m],u,v,q

def lin(C,D,P,Cj,Dj,uj,vj):
    return add(mul(Cj,P),mul(C,add(Dj,[uj])),[vj])

def mix(C,D,al,P,C1,D1,U1,C2,D2,U2,h,w):
    x,y=C1[1],C2[1]
    S=x*D2[2]+y*D1[2]-2*x*y
    D3=[w,h+S]
    Q3=add(scale(P,h),mul(C,D3),mul(C1,add(D2,[U2])),mul(C2,add(D1,[U1])),scale(mul(C1,C2),2*al))
    return D3,Q3

def forward(xs):
    C,D,a,U,V,b,R=coeffs(xs)
    Q=add(mul(C,add(D,scale(C,a),U)),V)
    Y=add(mul(D,Q),scale(C,b),R)
    P=add(D,scale(C,2*a),U)
    C1,D1,u1,v1,r1=one(xs[13:21])
    C2,D2,u2,v2,r2=one(xs[21:29])
    Q1=lin(C,D,P,C1,D1,u1,v1)
    Q2=lin(C,D,P,C2,D2,u2,v2)
    Y1=add(mul(D,Q1),mul(D1,Q),scale(C1,b),[r1])
    Y2=add(mul(D,Q2),mul(D2,Q),scale(C2,b),[r2])
    h,w=xs[29:31]
    D3,Q3=mix(C,D,a,P,C1,D1,u1,C2,D2,u2,h,w)
    Y3=add(mul(D,Q3),mul(D3,Q),mul(D1,Q2),mul(D2,Q1),[b*h])
    assert len(Y3)==7 and len(Y1)==len(Y2)==8 and Y[-1]==1
    return [Y,Y1,Y2,Y3]

def det(M,p):
    A=[row[:] for row in M]
    ans=1
    for i in range(len(A)):
        pick=next((j for j in range(i,len(A)) if A[j][i]%p),None)
        if pick is None:return 0
        if pick!=i:
            A[i],A[pick]=A[pick],A[i];ans=-ans
        ans=ans*A[i][i]%p
        v=pow(A[i][i],-1,p)
        for j in range(i+1,len(A)):
            k=v*A[j][i]%p
            A[j]=[(x-k*y)%p for x,y in zip(A[j],A[i])]
    return ans%p

def jac(xs,p):
    def flat(xs):
        Y,Y1,Y2,Y3=forward(xs)
        return Y[:-1]+Y1+Y2+Y3
    b=flat(xs)
    cols=[]
    for i in range(31):
        v=xs[:]
        v[i]+=p
        cols.append([((u-w)//p)%p for u,w in zip(flat(v),b)])
    return det(cols,p),det([row[8:16] for row in cols[13:21]],p)

def full_readout(xs):
    """Actual X-gates, with l for residue 1,2 and l^2 for residue 3."""
    C,D,a,U,V,b,R=coeffs(xs)
    C1,D1,u1,v1,r1=one(xs[13:21])
    C2,D2,u2,v2,r2=one(xs[21:29])
    h,w=xs[29:31]
    sigma=C1[1]*D2[2]+C2[1]*D1[2]-2*C1[1]*C2[1]
    # Lists in ascending powers of X containing ordinary SymPy polynomials in l.
    from sympy import symbols,expand
    L=symbols("ell")
    def parts(B,I,J,K=()):
        return [at((B,I,J,K)[i%4],i//4)*L**(0,1,1,2)[i%4]
                for i in range(4*len(B)-3)]
    CC=parts(C,C1,C2,[h])
    DD=parts(D,D1,D2,[w,h+sigma])
    UU=parts(U,[u1],[u2])
    VV=parts(V,[v1],[v2])
    RR=parts(R,[r1],[r2])
    Q=add(mul(CC,add(DD,scale(CC,a),UU)),VV)
    Y=add(mul(DD,Q),scale(CC,b),RR)
    slots=forward(xs)
    for i,entry in enumerate(Y):
        row=i%4
        wt=(0,1,1,2)[row]
        poly=expand(entry)
        assert all(poly.coeff(L,k)==0 for k in range(wt))
        assert poly.coeff(L,wt)==at(slots[row],i//4)
    return len(Y)


if __name__=='__main__':
    xs=list(range(1,32))
    assert full_readout(xs)==33
    assert jac(xs,101)==(71,47)
    print("Quarter map: actual 33 ordered output slots, determinants 71 and 47 modulo 101.")
