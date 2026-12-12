"""Exact six-row span, univariate substitution and outward integer sign checks.
The two callers supply different polynomials and different saturation schedules.
"""
from functools import lru_cache
from flint import fmpz_poly as PZ,nmod_poly

def check_rows(f,coords,den,rows,degree):
    @lru_cache(None)
    def mon(m):
        if not any(m):
            return PZ([1])
        k=next(i for i in range(7) if m[i])
        a=list(m)
        a[k]-=1
        return mon(tuple(a))*(coords+[den])[k]
    def ev(r):
        n=max(sum(m) for m in r)
        return sum((int(c)*mon((*m,n-sum(m))) for m,c in r.items()),PZ())
    for i,r in enumerate(rows[:6]):
        v=ev(r)
        q=v//f
        assert not (v-q*f)
    prime=1000003
    assert all(prime%i for i in range(2,1001))
    def mod(v):
        return nmod_poly([int(c)%prime for c in v],prime)
    r=mod(f)
    assert r.degree()==degree
    g,j,u,w,y,l=coords
    unit=-2*j+2*w+2*u-4*l if degree==149 else j
    for v in (y,u-y-den+2*l,w+den+2*l,unit,ev(rows[6])):
        assert r.gcd(mod(v)).degree()==0
    print("Univariate degree %d: squarefree, exact inverse and six equations; five units."%degree)


from flint import fmpz_poly
from itertools import combinations_with_replacement as cwr
def monoms(d):
    return [tuple(t.count(i) for i in range(6)) for j in range(d+1) for t in cwr(range(6),j)]
def base(D,rows):
    return [{tuple(a+b for a,b in zip(t,m)):int(v) for m,v in f.items()} for f in rows[:6] for t in monoms(D-max(map(sum,f)))]

def make(v):
    ans=fmpz_poly()
    for i,c in v:
        ans[i]=c
    return ans

def reduce(f,pivot,v):
    if f[pivot]:
        a,b=f[pivot],v[pivot]
        g=a.gcd(b)
        f=f*(b//g)-v*(a//g)
        assert not f[pivot]
        c=f.content()
        if c>1:f=f//c
    return f

def upper_bound(plan,rows,D,columns,rank):
    mm=monoms(D)
    mm.sort(key=lambda m:(sum(m),*[-x for x in m[::-1]]))
    pos={m:i for i,m in enumerate(mm)}
    shifts=[[pos[(*m[:k],m[k]+1,*m[k+1:])] for m in mm if sum(m)<D] for k in range(6)]

    assert len(mm)==columns
    pv={}
    yless=[i for i,m in enumerate(mm) if m[4]==0][::-1]
    basis=base(D,rows)
    def sat(ii):
        while piv and piv[0]<=ii:
            i=piv.pop(0)
            f=pv[i]
            for j in yless:
                if not f[j]:continue
                if j not in sy:
                    sy[j]=f
                    break
                f=reduce(f,j,sy[j])
            else:
                if i==ii:
                    assert all(mm[m][4]>=1 for m,c in enumerate(f) if c)
                    return make((pos[(*mm[m][:4],mm[m][4]-1,mm[m][5])],c) for m,c in enumerate(f) if c)
        raise ValueError(ii)
    for lead,n in plan:
        if lead==-1:
            piv=sorted(pv)
            sy={}
            continue
        assert 0<=lead<len(mm)
        if isinstance(n,int):v=make((pos[m],c) for m,c in basis[n].items())
        elif n[0]=='s':v=sat(n[1])
        else:
            assert 0<=n[1]<6 and sum(mm[n[0]])<D
            v=make((shifts[n[1]][m],c) for m,c in enumerate(pv[n[0]]) if c)
        while v.degree()>lead:
            k=v.degree()
            v=reduce(v,k,pv[k])
        assert v.degree()==lead and lead not in pv
        pv[lead]=v
    free=[m for j,m in enumerate(mm) if j not in pv]
    assert len(pv)==rank and len(free)==columns-rank and max(map(sum,free))==D-2
    print("Integer replay:",columns,"columns,",rank,"pivots,",len(free),"survivors of degree <=",D-2)


def sign(v):
    return (v>0)-(v<0)

def certify_roots(f):
    # Subdivide the positive and negative half-lines by Descartes' rule.
    shift=PZ([1,1])
    def rev(p):
        return PZ(list(reversed(p.coeffs())))
    def sub(p,a,b,c,d):
        nonlocal calls
        calls+=1
        assert calls<=8000 and p.degree()==f.degree() and p[0]
        s=[sign(i) for i in p if i]
        var=sum(v!=w for v,w in zip(s,s[1:]))
        if not var:
            return
        if var==1 and b and d:
            yield a,b,c,d
            return
        yield from sub(rev(rev(p)(shift)),a,b,a+c,b+d)
        if d==0 and f.degree()==211:
            yield from sub(p(PZ([1,2])),a+c,b+d,2*c,0)
        else:
            yield from sub(p(shift),a+c,b+d,c,d)
    calls=0
    intervals=[*sub(f,0,1,1,0),*sub(f(PZ([0,-1])),0,1,-1,0)]
    assert len(intervals)=={149:31,211:53}[f.degree()]
    return intervals

def interval(f,p,bits):
    # endpoints scaled by 2^bits, bounds scaled by 2^(2*bits)
    x,y=p-4,p+4
    l=r=0
    for a in reversed(f.coeffs()):
        m=int(a)<<(2*bits)
        e=(l*x,l*y,r*x,r*y)
        l=m+(min(e)>>bits)
        r=m-((-max(e))>>bits)
    return l,r

def divs(a,b):
    lo,hi=a
    m,n=b
    assert m*n>0
    cut=[(x<<192)//y for x in a for y in b]
    return min(cut),max(cut)+1

def sumv(*v):
    return sum(y[0] for y in v),sum(y[1] for y in v)

def scale(a,x):
    y=a*x[0],a*x[1]
    return (min(y),max(y))

def mulv(a,b):
    t=[x*y for x in a for y in b]
    return min(t)>>192,-((-max(t))>>192)

def sg(a):
    assert a[0]*a[1]>0
    return sign(a[0])

def evalrows(V,rows,degree):
    @lru_cache(None)
    def mon(m):
        if not any(m):return (1<<192,1<<192)
        i=next(i for i,x in enumerate(m) if x)
        t=list(m)
        t[i]-=1
        return mulv(mon(tuple(t)),V[i])
    def ev(row):
        return sumv(*(scale(c,mon(m)) for m,c in row.items()))
    def diff(row,k):
        return sumv(*(scale(c*m[k],mon((*m[:k],m[k]-1,*m[k+1:]))) for m,c in row.items() if m[k]))
    M=[[diff(row,j) for j in range(6)] for row in rows[:6]]
    @lru_cache(None)
    def det(cols):
        if not cols:return (1<<192,1<<192)
        return sumv(*(scale((-1)**i,mulv(M[6-len(cols)][j],det(cols[:i]+cols[i+1:])))
                      for i,j in enumerate(cols)))
    G,J,U,W,Y,L=V
    O=(1<<192,1<<192)
    s=sumv(U,scale(-1,Y),scale(-1,O),scale(2,L))
    t=sumv(W,O,scale(2,L))
    r=J if degree==211 else sumv(scale(-2,J),scale(2,W),scale(2,U),scale(-4,L))
    F6=ev(rows[6])
    return tuple(map(sg,[Y,s,t,r,F6,det(tuple(range(6)))]))

def evaluate(f,C,D,proposals,rows,bits):
    ans=[]
    for i,((a,b,c,d),p0) in enumerate(zip(certify_roots(f),proposals,strict=True)):
        assert ((p0-4)*b-(a<<bits))*((p0-4)*d-(c<<bits))<0
        assert ((p0+4)*b-(a<<bits))*((p0+4)*d-(c<<bits))<0
        # Evaluate both endpoints exactly on a fixed point grid
        def exact_sgn(p):
            lo=hi=0
            for z in reversed(f.coeffs()):
                m=int(z)<<(2*bits)
                e=(lo*p,hi*p)
                lo=m+(min(e)>>bits)
                hi=m-((-max(e))>>bits)
            return sg((lo,hi))
        assert exact_sgn(p0-4)*exact_sgn(p0+4)<0
        d0=interval(D,p0,bits)
        v=[divs(interval(g,p0,bits),d0) for g in C]
        signs=evalrows(v,rows,f.degree())
        ans.append(signs)
    return ans
