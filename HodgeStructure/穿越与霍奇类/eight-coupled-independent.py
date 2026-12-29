"""Independent check for the rank-six kernel and the two-term extension."""
from collections import defaultdict
if not __debug__: raise RuntimeError('Do not run with -O.')
from functools import lru_cache

def sumforms(*xs):
    out=defaultdict(int)
    for x in xs:
        for u,c in x.items():
            out[u]+=c
    return {u:c for u,c in out.items() if c}

def times(n,x):
    return {u:n*c for u,c in x.items() if n*c}

@lru_cache(maxsize=50000)
def mon(u,v):
    if set(u).intersection(v):
        return (),0
    return tuple(sorted(u+v)),(-1)**sum(a>b for a in u for b in v)

one={():1}
def wedge(*xs):
    out=one
    for x in xs:
        nxt=defaultdict(int)
        for u,c in out.items():
            for v,d in x.items():
                t,s=mon(u,v)
                nxt[t]+=s*c*d
        out={u:c for u,c in nxt.items() if c}
    return out

def axes(pos):
    return [{(i,):1} for i in range(pos,pos+4)]

def lin(x,y,c=1):
    return [sumforms(a,times(c,b)) for a,b in zip(x,y)]

def Q(x,y):
    return sumforms(*(times(c,wedge(x[i],y[i^1])) for i,c in enumerate([1,-1,-1,1])))

def q(x):
    def f(i,j,k,l,c=1):
        return sumforms(wedge(x[i],x[j]),times(c,wedge(x[k],x[l])))
    return [f(0,1,2,3),f(0,2,1,3,-1),f(0,3,1,2),
            f(0,1,2,3,-1),f(0,2,1,3),f(0,3,1,2,-1)]

sgn=[1]*3+[-1]*5
def cross(x,y):
    return sumforms(*(times(s,wedge(u,v)) for s,u,v in zip(sgn,q(x),q(y))))
def W(x,y):
    return sumforms(one,times(-6,wedge(*x)),times(-6,wedge(*y)),
                    times(-1,cross(x,y)),times(16,wedge(*(x+y))))

# S integral for the composite kernel
a,b=axes(0),axes(4)
p,m=lin(a,b),lin(a,b,-1)
assert sumforms(times(2,one),times(-2,wedge(*p)),times(-2,wedge(*m)),
                times(-1,cross(p,m)),times(8,wedge(*(p+m))))==times(2,
     wedge(sumforms(one,times(-8,wedge(*a))),sumforms(one,times(-8,wedge(*b)))))
x,y,z,w=map(axes,[0,4,8,12])
P=[sumforms(t,u,times(c,sumforms(v,r))) for t,u,v,r,c in zip(
    q(x),q(z),q(y),q(w),[1,1,1,-1,1,1])]
P.extend([sumforms(Q(x,y),Q(z,w)),sumforms(Q(x,w),times(-1,Q(y,z)))])
omega2=sumforms(*(times(s,wedge(t,t)) for s,t in zip(sgn,P)))
# One block. Output x,y are kept as first eight coordinates.
# Each summand comes directly from choosing 1 or one pair in the Poincare exponential.
u=axes(8)
kernel=wedge(*(sumforms(one,times(c,wedge(a,y[i^1])))
               for i,(a,c) in enumerate(zip(lin(x,u,2),[1,-1,-1,1]))))
@lru_cache(None)
def tint(first,second):
    src=lin(x,u)+u
    integrand=wedge(kernel,*(src[i] for i in first),*(u[i-4] for i in second))
    return {t[:-4]:c for t,c in integrand.items() if t[-4:]==(8,9,10,11)}
def integrate(f):
    ans=defaultdict(int)
    for a1,v1 in f.items():
        for a2,v2 in W(a,b).items():
            # 1,4 ; 2,3 to 1,2 ; 3,4. Both 2,3 factors have even degree.
            fst=tint(tuple(i for i in a1 if i<4),tuple(i+4 for i in a2 if i<4))
            snd=tint(tuple(i-4 for i in a2 if i>=4),tuple(i for i in a1 if i>=4))
            for l,c in fst.items():
                for r,d in snd.items():
                    ans[l+tuple(i+8 for i in r)]+=v1*v2*c*d
    return {t:c for t,c in ans.items() if c}
def deg(f,k): return {m:c for m,c in f.items() if len(m)==k}

def divide(x,k):
    assert all(c%k==0 for c in x.values())
    return {m:c//k for m,c in x.items()}

all_C=[]
head=[{} for i in range(6)]
ee,ZZ={},{}
for sign,xy,tr in [(1,m,a),(-1,p,b)]:
    C=wedge(sumforms(one,times(-2,wedge(*xy))),sumforms(one,times(-8,wedge(*tr))))
    T=wedge(wedge(*xy),sumforms(one,times(-8,wedge(*tr))))
    assert integrate(C)[()]==128 and integrate(T)[()]==-32
    assert deg(integrate(C),2)==times(48*sign,sumforms(P[7],times(-1,P[6])))
    ee=sumforms(ee,times(-sign,C),times(-4*sign,T))
    ZZ=sumforms(ZZ,times(sign,C))
    for j,e in enumerate(q(xy)):
        head[j]=sumforms(head[j],wedge(e,sumforms(one,times(-8,wedge(*tr)))))
    all_C.append(C)
assert sumforms(*all_C)==times(2,W(a,b))
data=[divide(v,2) for v in head]+[divide(sumforms(ee,times(sign,ZZ)),4) for sign in (-1,1)]
rows=list(map(integrate,data))
pure=integrate(W(a,b))
assert pure[()]==128 and deg(pure,4)==times(-16,omega2)
assert all(deg(v,2)==times(48,p) and () not in v for v,p in zip(rows,P))

# Use J^{-1}P_i itself for a 2x generator, avoiding the signed Clifford frame.
def mat(p):
    d={}
    for (i,j),c in p.items():
        d[i]=(j,c)
        d[j]=(i,-c)
    assert len(d)==16
    return d
J=mat(P[0])
def generator(p):
    A=mat(p)
    d={}
    for i,(j,c) in J.items():
        k,t=A[j]
        d[i]=k,-c*t
    return d

def derive(x,d):
    out=defaultdict(int)
    for t,b in x.items():
        for i,j in enumerate(t):
            k,c=d[j]
            if k!=j and k in t: continue
            perm=t[:i]+(k,)+t[i+1:]
            out[tuple(sorted(perm))]+=c*b*(-1)**sum(
                min(j,k)<a<max(j,k) for a in t)
    return {t:c for t,c in out.items() if c}

for n in range(1,8):
    g=generator(P[n])
    for i,(j,v) in g.items():
        k,u=g[j]
        assert k==i and v*u==-sgn[n]
    assert not derive(pure,g)
    for basis in [P,rows]:
        for i,v in enumerate(basis):
            ref=times(2,basis[n]) if i==0 else times(-2*sgn[n],basis[0]) if i==n else {}
            assert derive(v,g)==ref
print("Both slopes and pushdown. rank 128, Omega=-32, eight mixed coefficients 48.")
print("Seven generators J^-1 P_i. Exact pure and all mixed rows, all degrees, pass.")
