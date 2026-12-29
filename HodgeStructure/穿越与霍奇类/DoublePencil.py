"""Two-parameter family of double planes, exact rank witness via polynomial relations."""
from math import isqrt
from functools import lru_cache

def mono(n):
    return [(n-j-k,j,k) for k in range(n+1) for j in range(n+1-k)]

def plus(v,w):
    return tuple(x+y for x,y in zip(v,w))

def diff(v,i):
    return tuple(x-int(i==j) for j,x in enumerate(v))

def times(A,B):
    C={}
    for x,a in A.items():
        for y,b in B.items():
            z=plus(x,y)
            C[z]=C.get(z,0)+a*b
    return {x:a for x,a in C.items() if a}

def facprod(A,n):
    z={(0,0,0):1}
    for _ in range(n):z=times(z,A)
    return z

def test(alpha,beta,p,upto=7):
    # Y Z^5 + (alpha (X-Y)^5 + beta X^4 Y)(Z+X).
    # After Z <- Z-X and division by beta this is the symmetric model
    # with (a,b)=(-alpha/beta,1/beta). The parameter change is invertible.
    assert p>2 and all(p%i for i in range(2,isqrt(p)+1))
    L={(0,0,1):1,(1,0,0):1}
    T=times(facprod({(1,0,0):1,(0,1,0):-1},5), L)
    U=times({(4,1,0):1},L)
    F={(0,1,5):1}
    for m,a in [(T,alpha),(U,beta)]:
        for i,x in m.items(): F[i]=F.get(i,0)+a*x
    F={x:a for x,a in F.items() if a}
    def inc(A,t,b):
        if not b:return
        z=(A.get(t,0)+b)%p
        if z:A[t]=z
        else: A.pop(t,None)
    def add(v,a,w):
        if a%p:
            for t,b in w.items():inc(v,t,a*b)
    def red(v,M,w=None):
        for i,(u,g) in M.items():
            b=v.get(i,0)
            if b:
                add(v,-b,u)
                if w is not None:add(w,-b,g)
        return v
    def enter(rows,v,w=None):
        red(v,rows,w)
        if v:
            i=min(v)
            a=pow(v[i],-1,p)
            rows[i]=({j:a*b%p for j,b in v.items()},None if w is None else {j:a*b%p for j,b in w.items()})
    jac={}
    for i in range(3):
        for a in mono(8):
            w={diff(plus(m,a),i):c*m[i]%p for m,c in F.items() if m[i]%p}
            enter(jac,w,{(i,a):1})
    assert len(jac)==105
    lifts={}
    for a in mono(13):
        w={}
        assert not red({a:p-1},jac,w)
        lifts[a]=w
        chk={}
        for (i,v),b in w.items():
            for m,c in F.items():
                if m[i]:inc(chk,diff(plus(m,v),i),c*m[i]*b)
        assert chk=={a:1}
    z12={}
    for i in range(3):
        for a in mono(7):
            v={}
            for m,c in F.items():
                if m[i] or a[i]:inc(v,diff(plus(m,a),i),c*(3*m[i]-2*a[i]))
            enter(z12,v)
    assert len(z12)==70
    @lru_cache(None)
    def down(m):
        n=sum(m)
        if n==12:
            return red({m:1},z12)
        assert n>=18 and n%6==0
        a=min(13,m[0]);b=min(13-a,m[1])
        s=(a,b,13-a-b)
        t=tuple(x-y for x,y in zip(m,s))
        c=2*pow(n//3-1,-1,p)
        v={}
        for (i,x),h in lifts[s].items():
            y=plus(x,t)
            if y[i]:add(v,h*y[i]*c,down(diff(y,i)))
        return v
    rows={}
    res=[]
    yes=[]
    for k in range(upto+1):
        for i in range(k+1):
            f=times(times(facprod(T,i),facprod(U,k-i)),facprod(F,max(0,2-k)))
            w={}
            for m,c in f.items():add(w,c,down(m))
            n=len(rows)
            enter(rows,w)
            if len(rows)>n:yes.append((i,k-i))
        res.append(len(rows))
        if len(rows)==21:break
    print(alpha,beta,p,res,yes,flush=True)
    return res,yes

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for p in (101, 251, 1009, 4001, 10007):
        ranks, positions = test(1, 1, p)
        assert ranks == [1, 3, 6, 10, 15, 18, 20, 21]
        assert len(positions) == 21
