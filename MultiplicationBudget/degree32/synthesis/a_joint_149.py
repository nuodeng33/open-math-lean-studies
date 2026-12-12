"""Exact verification of the 149 solutions of the six joint heads, saturated at b^2.
All ambient coefficients are integral, with integer outward rounding for root signs.
The data are untrusted. No external solver is invoked.
"""
from ast import literal_eval
from pathlib import Path
import lzma
from hashlib import sha256
from flint import fmpz_poly as PZ,nmod_poly
from math import lcm
from functools import lru_cache
from a_joint_certificate import integer_rows

def data():
    buf=Path(__file__).with_name("a_joint_149.xz").read_bytes()
    assert sha256(buf).hexdigest()=="30e94d56ca208fb779b1f04f3e02705184b3928675e07f171f9cb1a6614e5643"
    return literal_eval(lzma.decompress(buf).decode("ascii"))


def read(s):
    assert s[:5]==[0,7,149,['Z','g','K','u','w','b','l'],[0,0,0,0,0,0,1]]
    z=s[5][1]
    f=PZ(z[0][1])
    d=PZ(z[1][1])
    assert f.degree()==149 and d==f.derivative() and f.gcd(d).degree()==0
    D=lcm(*(a[1] for a in z[2]))
    assert D and all(D%a[1]==0 for a in z[2])
    den=d*D
    coords=[PZ(a[0][1])*(-D//a[1]) for a in z[2]]
    test=coords[0]*coords[-1]-den*den
    assert (test//f)*f==test
    return f,coords[1:]+[den*PZ([0,1])],den


def check(f,coords,den):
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
    for i,r in enumerate(integer_rows()[:6]):
        v=ev(r)
        q=v//f
        assert not (v-q*f)
    prime=1000003
    assert all(prime%i for i in range(2,1001))
    def mod(v):
        return nmod_poly([int(c)%prime for c in v],prime)
    r=mod(f)
    assert r.degree()==149
    g,j,u,w,y,l=coords
    for v in (y,u-y-den+2*l,w+den+2*l,-2*j+2*w+2*u-4*l,ev(integer_rows()[6])):
        assert r.gcd(mod(v)).degree()==0
    print("Univariate degree 149: squarefree, exact inverse and six equations; five units.")


from flint import fmpz_poly
from itertools import combinations_with_replacement as cwr
def monoms(d):
    return [tuple(t.count(i) for i in range(6)) for j in range(d+1) for t in cwr(range(6),j)]
def base(D):
    return [{tuple(a+b for a,b in zip(t,m)):int(v) for m,v in f.items()} for f in integer_rows()[:6] for t in monoms(D-max(map(sum,f)))]
D=6
mm=monoms(D)
mm.sort(key=lambda m:(sum(m),*[-x for x in m[::-1]]))
pos={m:i for i,m in enumerate(mm)}
shifts=[[pos[(*m[:k],m[k]+1,*m[k+1:])] for m in mm if sum(m)<D] for k in range(6)]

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

def upper_bound(plan):
    assert len(mm)==924
    pv={}
    yless=[i for i,m in enumerate(mm) if m[4]==0][::-1]
    basis=base(D)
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
    assert len(pv)==775 and len(free)==149 and max(map(sum,free))==4
    print("Integer replay: 924 columns, 775 pivots, all 149 survivors of degree <= 4.")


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
        assert calls<=8000 and p.degree()==149 and p[0]
        s=[sign(i) for i in p if i]
        var=sum(v!=w for v,w in zip(s,s[1:]))
        if not var:
            return
        if var==1 and b and d:
            yield a,b,c,d
            return
        yield from sub(rev(rev(p)(shift)),a,b,a+c,b+d)
        yield from sub(p(shift),a+c,b+d,c,d)
    calls=0
    intervals=[*sub(f,0,1,1,0),*sub(f(PZ([0,-1])),0,1,-1,0)]
    assert len(intervals)==31
    return intervals

def interval(f,p):
    # endpoints scaled by 2^512, values by 2^1024
    x,y=p-4,p+4
    l=r=0
    for a in reversed(f.coeffs()):
        m=int(a)<<1024
        e=(l*x,l*y,r*x,r*y)
        l=m+(min(e)>>512)
        r=m-((-max(e))>>512)
    return l,r

def divs(a,b):
    lo,hi=a
    m,n=b
    assert m*n>0
    cut=[(x<<128)//y for x in a for y in b]
    return min(cut),max(cut)+1

def sumv(*v):
    return sum(y[0] for y in v),sum(y[1] for y in v)

def scale(a,x):
    y=a*x[0],a*x[1]
    return (min(y),max(y))

def mulv(a,b):
    t=[x*y for x in a for y in b]
    return min(t)>>128,-((-max(t))>>128)

def sg(a):
    assert a[0]*a[1]>0
    return sign(a[0])

def evalrows(V):
    @lru_cache(None)
    def mon(m):
        if not any(m):return (1<<128,1<<128)
        i=next(i for i,x in enumerate(m) if x)
        t=list(m)
        t[i]-=1
        return mulv(mon(tuple(t)),V[i])
    def ev(row):
        return sumv(*(scale(c,mon(m)) for m,c in row.items()))
    def diff(row,k):
        return sumv(*(scale(c*m[k],mon((*m[:k],m[k]-1,*m[k+1:]))) for m,c in row.items() if m[k]))
    rows=integer_rows()
    M=[[diff(row,j) for j in range(6)] for row in rows[:6]]
    @lru_cache(None)
    def det(cols):
        if not cols:return (1<<128,1<<128)
        return sumv(*(scale((-1)**i,mulv(M[6-len(cols)][j],det(cols[:i]+cols[i+1:])))
                      for i,j in enumerate(cols)))
    G,J,U,W,Y,L=V
    O=(1<<128,1<<128)
    s=sumv(U,scale(-1,Y),scale(-1,O),scale(2,L))
    t=sumv(W,O,scale(2,L))
    r=sumv(scale(-2,J),scale(2,W),scale(2,U),scale(-4,L))
    F6=ev(rows[6])
    return tuple(map(sg,[Y,s,t,r,F6,det(tuple(range(6)))]))

def evaluate(f,C,D,proposals):
    ans=[]
    for i,((a,b,c,d),p0) in enumerate(zip(certify_roots(f),proposals,strict=True)):
        assert ((p0-4)*b-(a<<512))*((p0-4)*d-(c<<512))<0
        assert ((p0+4)*b-(a<<512))*((p0+4)*d-(c<<512))<0
        # Evaluate both endpoints exactly on a fixed point grid
        def exact_sgn(p):
            lo=hi=0
            for z in reversed(f.coeffs()):
                m=int(z)<<1024
                e=(lo*p,hi*p)
                lo=m+(min(e)>>512)
                hi=m-((-max(e))>>512)
            return sg((lo,hi))
        assert exact_sgn(p0-4)*exact_sgn(p0+4)<0
        d0=interval(D,p0)
        v=[divs(interval(g,p0),d0) for g in C]
        signs=evalrows(v)
        ans.append(signs)
    print("real",len(ans),"positive Y",sum(t[0]>0 for t in ans))
    for tau in (1,-1):
        pairs=[(-tau*f6*r*s,f6*j*r*y*s) for y,s,t,r,f6,j in ans]
        counts=[(sum(e==q for e,i in pairs),sum(i for e,i in pairs if e==q)) for q in (1,-1)]
        assert counts==([(18,4),(13,5)] if tau==1 else [(13,5),(18,4)])
        print("tau sign",tau,"(real count, signed count) at each end",counts)
    return ans



def jacobian():
    # theta=t, tau=h. Columns (G,j,U,W,Y,L,t) -> original shifted coordinates.
    import sympy as sp
    G,j,U,W,Y,L,t,h=sp.symbols("G j U W Y L t h")
    r=-2*j+2*W+2*U-4*L
    s=U-Y-1+2*L
    v=W+1+2*L
    # Block triangular factorization via (r,s,v,L,G,Y,t).
    J1=sp.Matrix([r,s,v,L,G,Y,t]).jacobian([G,j,U,W,Y,L,t])
    Z=sp.Matrix([1/(t**3*Y),1/(t**2*Y)]).jacobian([Y,t])
    r,s,v=sp.symbols("r s v")
    J2=sp.Matrix([t**9*Y**4*h/r,t**3*Y*h*s/r,t**2*Y*h*v/r,
                  t**5*Y**2*h*(1-L)/r,t**10*Y**4*h**2*G/r**2]).jacobian([r,s,v,L,G])
    assert sp.cancel(J1.det()*J2.det()*Z.det()+2*h**6*Y**9*t**23/r**7)==0
    # All exponents of the auxiliary square root b must be even.
    from a_shift_high import ee
    from a_joint_certificate import amplitude
    w=(8,14,15,12,24,3,2,*range(16,1,-1),*range(29,16,-1))
    fields=(29,38,39,41,65,65,67)
    powers=(2,3,3,3,5,5,5)
    parity=(1,0,1,1,1,1,1)
    for f,k,D,p in zip(ee,fields,powers,parity):
        assert f.degrees()[22]==int(k==67)
        for m in f.monoms():
            assert sum(a*b for a,b in zip(w,m))==k
            assert amplitude(m)>=D
            assert (k-16*D-p)%2==0
    assert sum(fields)-17*sum(powers)==-98
    assert sum(fields)-16*sum(powers)-sum(parity)==-78
    print("Shifted coordinate Jacobian, seven weights and descent verified.")


if __name__=="__main__":
    jacobian()
    s,plan,proposals=data()
    f,C,D0=read(s)
    check(f,C,D0)
    evaluate(f,C,D0,proposals)
    upper_bound(plan)
