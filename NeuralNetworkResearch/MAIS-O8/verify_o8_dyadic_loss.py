"""Finite checks for DYADIC-LOSS-DRIFT. No infinite-time inference."""
from fractions import Fraction as Q
from itertools import product
from math import exp, log1p
from random import Random
from verify_o8_quiet_stretches import advance, dot, norm2, grid


def exact():
    cnt, peak = 0, 0
    for rows in (list(product([-2,0,3],repeat=5)),list(product([-1,1],repeat=6))):
        for seq in rows:
            n = len(seq)
            for N in (1,2,4,8):
                full = sum(sum(seq[max(0,t-N):t+1])**2 for t in range(n+N))
                pairs = sum(seq[t]*sum(seq[max(0,t-k):t]) for t in range(n)
                            for k in range(1,N+1))
                assert full == 2*pairs+(N+1)*norm2(seq)
                cnt += 1
            for s,x in enumerate(seq):
                ds = [i-s for i in range(s+1,n) if (seq[i]>0) != (x>0)]
                if ds:
                    total = sum(Q(sum(d<=N for d in ds),(N+1)**2) for N in (1,2,4,8))
                    assert total*ds[0] <= 2
                    assert abs(x)<=sum(abs(b-a) for a,b in zip(
                        seq[s:s+ds[0]],seq[s+1:s+ds[0]+1],strict=True))
                    peak += 1
    print("Exact square expansions",cnt,"first switch charges",peak)


def maxima():
    rng = Random(113927)
    cnt = 0
    for _ in range(120):
        a = [Q(rng.randrange(-10,11)) for _ in range(14)]
        R = [Q(rng.randrange(9),8) for x in a]
        D = sum(x*x*r for x,r in zip(a,R,strict=True))
        q = sum((x-y)**2 for x,y in zip(a[1:],a))
        for M in (1,2,8,32):
            P = [max(sum(R[i:i+l])/l for l in range(1,min(M,len(a)-i)+1))
                 for i in range(len(a))]
            for z in set(P)-{0}:
                assert z*sum(x*x for x,p in zip(a,P,strict=True) if p>=z) <= 4*D+6*M*M*q
                cnt += 1
    print("Weighted maximal tests",cnt)


def update(X, weights, state, eta):
    a, u = state
    g, h = [0.0]*len(a), [[0.0]*3 for _ in a]
    loss = 0
    for p, w in zip(X,weights,strict=True):
        y = 1 if p[2]>p[1] else -1
        z = [max(dot(row,p),0) for row in u]
        signed = y*dot(z,a)
        loss += w*(max(0.0,-signed)+log1p(exp(-abs(signed))))
        v = exp(-abs(signed))
        beta = w*(v if signed>=0 else 1)/(1+v)
        for j,x in enumerate(z):
            if x>0:
                g[j] += beta*y*x
                h[j] = advance(h[j],beta*y,p)
    d = tuple(g)+tuple(x*y for x,row in zip(a,h,strict=True) for y in row)
    new = advance(a,eta,g),[advance(v,eta*x,row) for v,x,row in zip(u,a,h,strict=True)]
    return new, -loss, d


def trajectory():
    rng = Random(44139)
    tests = flips = 0
    for L, m, scale in product((4,6),(1,2,4),(0.1,1,8,200)):
        B = 2*L+1
        X = grid(L,False)
        weights = [0.7*(p[2]==L)/L+0.3/L**2 for p in X]
        eta = 1/128
        def coeff():
            return scale*rng.uniform(-1,1)
        state = [coeff() for j in range(m)],[[coeff() for _ in range(3)] for j in range(m)]
        row = []
        for t in range(40):
            new,G,d = update(X,weights,state,eta)
            row.append((state,G,d))
            state = new
        for t, ((a,u), G,d) in enumerate(row):
            for lag in range(1,9):
                (b,v),old,_ = row[max(0,t-lag)]
                da = tuple(x-y for x,y in zip(a,b,strict=True))
                du = tuple(x-y for r,s in zip(u,v,strict=True) for x,y in zip(r,s,strict=True))
                err = B*(norm2(da)*norm2(du))**0.5
                for j in range(m):
                    for p,weight in zip(X,weights,strict=True):
                        if (dot(u[j],p)>0) != (dot(v[j],p)>0):
                            flips += 1
                            err += weight*abs(a[j]*dot(v[j],p))
                rhs = dot(d,da+du)-err
                assert G-old >= rhs-1e-10*(1+abs(G)+abs(old)+abs(rhs))
                tests += 1
    assert flips
    print("Two-time logistic checks",tests,"gate disagreements",flips)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    exact()
    maxima()
    trajectory()
