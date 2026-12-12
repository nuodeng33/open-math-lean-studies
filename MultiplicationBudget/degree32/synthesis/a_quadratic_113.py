"""Exact quadratic dominance chart with unit physical K.
The rows, integer span and univariate isomorphism require no external solver.
"""
from a_shift_high import ctx,K,g,u,w,l,b,one,ee
from a_shift_zero import symbols,names,sp
from itertools import product,combinations
from joint_six_replay import make,reduce,sign
from hashlib import sha256
import lzma

def data():
    buf=Path(__file__).with_name("a_quadratic_113.xz").read_bytes()
    assert sha256(buf).hexdigest()=="7ed9af07a81b0e704fb8032f48d1127c9b336bf654f2058810c14327d5e8971b"
    return literal_eval(lzma.decompress(buf).decode("ascii"))


def exclude_regular():
    k,U,V,h,G=names[:5]
    z=sp.Symbol('z')
    def equations(i,j):
        args=list(ctx.gens())
        args[:7]=[K,K*u,K*w,K*l,K*K*g,one*j,one*i]
        args[7:]=[ctx.constant(0)]*28
        return [symbols(f.compose(*args)//K**m) for f,m in zip(ee,[2,3,3,3,5,5,5])]
    f=equations(0,1)
    f=[v.subs({h:U*V/2}) for v in f]
    assert f[0]==0 and f[3].diff(G)==4
    d=sp.solve(f[3],G)[0]
    assert list(sp.groebner([v.subs({G:d}) for v in f[:6]]+[z*k-1],
                            z,k,V,U,domain=sp.QQ))==[1]
    f=equations(1,0)
    assert f[0]==2*U*V
    assert list(sp.groebner([v.subs({U:0}) for v in f[:6]]+[z*k*V-1],
                            z,k,G,h,V,domain=sp.QQ))==[1]
    print("Linear dominant head empty; quadratic dominant head forces V=0.")


def exclude_g():
    from a_shift_high import S,L
    args=list(ctx.gens())
    args[:7]=[K,0*one,0*one,K*l,0*one,one,0*one]
    args[7:]=[0*one]*28
    assert L.compose(*args)==2*K
    args[:7]=[K,K*u,K*w,K*l,K*K*g,b,one]
    args[7:22]=[S[i] for i in range(15)]
    f=[e.compose(*args)//K**n for e,n in zip(ee,[2,3,3,3])]
    sub={2:0,5:0,1:0,4:0,**{i:0 for i in range(7,35)}}
    k,h=names[0],names[3]
    z=sp.Symbol('z')
    ff=[f[0],f[3].derivative(4),(S[13]-4*b)*f[1]-(S[14]-4)*f[2],f[3]]
    mat=sp.Matrix([[symbols(ww.derivative(j).subs(sub)) for j in (5,20)] for ww in ff])
    minors=[sp.expand(mat[list(I),:].det()) for I in combinations(range(4),2)]
    assert list(sp.groebner(minors+[k*z-1],z,k,h,domain=sp.QQ))==[1]
    print("No reciprocal-g boundary in either dominant chart.")


def expressions():
    args=list(ctx.gens())
    args[:7]=[K,K*u,K*w,K*l,K*K*g,b,one]
    f=[]
    for eq,n in zip(ee,[2,3,3,3,5,5,5]):
        z=eq.compose(*args)
        if n==5 and len(f)==6:
            assert z.derivative(22)==2*u*K**4
            z=z.subs({22:0})
        z=z.subs({i:0 for i in range(22,35)})
        assert not z%K**n
        f.append(z//K**n)
    sub={2:0,5:0,**{i:0 for i in range(7,35)}}
    k,U,V,h,G=names[:5]
    for i,row in enumerate(f):
        for m in row.monoms():
            assert (m[2]+m[5]+sum((23-i)*m[i] for i in range(7,22))+
                    sum((51-i)*m[i] for i in range(22,35)))%2==int(i!=1)
    mat=sp.Matrix([[symbols(f[i].derivative(j).subs(sub)) for j in (2,5,20)]
                   for i in (0,2,3,4,5,6)])
    q1=symbols(f[1].subs(sub))
    mins=[sp.expand(mat[list(I),:].det()) for I in combinations(range(5),3)]
    rows=[q1,*mins]
    m0,n0=sp.symbols('m0 n0')
    main=list(mat*sp.Matrix([m0,n0,1]))
    main.insert(1,q1)
    def integer(f,vs):
        den,z=sp.Poly(f,*vs,domain=sp.QQ).clear_denoms()
        assert den>0
        return {m:int(c) for m,c in z.terms()}
    vs=(G,U,h,k)
    raw=[integer(f,vs) for f in rows]
    det=mat[:2,:2].det()
    v1=mat[:2,[1,2]].det()
    v2=-mat[:2,[0,2]].det()
    N=sp.expand(mat[5,0]*v1+mat[5,1]*v2+mat[5,2]*det)
    items=[integer(p,vs) for p in (det,U,v1,v2,N)]
    mr=[integer(p,(k,U,m0,h,G,n0)) for p in main]

    return raw,items,mr

def wt(m):return sum(m)+m[0]+m[3]
def monoms(d):
    return [m for m in product(range(d//2+1),range(d+1),range(d+1),range(d//2+1)) if wt(m)<=d]
def base(D,rows):
    return [{tuple(a+b for a,b in zip(t,m)):int(v) for m,v in f.items()} for f in rows for t in monoms(D-max(map(wt,f)))]
D=12
mm=monoms(D)
mm.sort(key=lambda m:(wt(m),*[-x for x in m[::-1]]))
pos={m:i for i,m in enumerate(mm)}
shifts=[[pos.get((*m[:k],m[k]+1,*m[k+1:])) for m in mm] for k in range(4)]


def upper_bound(plan,rows):
    assert len(mm)==588
    pv={}
    yless=[i for i,m in enumerate(mm) if m[3]==0][::-1]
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
                    assert all(mm[m][3]>0 for m,c in enumerate(f) if c)
                    return make((pos[(*mm[m][:3],mm[m][3]-1)],c) for m,c in enumerate(f) if c)
        raise ValueError(ii)
    for lead,n in plan:
        if lead==-1:
            piv=sorted(pv)
            sy={}
            continue
        assert 0<=lead<len(mm)
        if isinstance(n,int):v=make((pos[m],c) for m,c in basis[n].items())
        elif n[0]=='s':v=sat(n[1])
        else:v=make((shifts[n[1]][m],c) for m,c in enumerate(pv[n[0]]) if c)
        while v.degree()>lead:
            k=v.degree()
            v=reduce(v,k,pv[k])
        assert v.degree()==lead and lead not in pv
        pv[lead]=v
    assert len(pv)==475
    assert max(wt(m) for i,m in enumerate(mm) if i not in pv)==9
    print("Weighted integer span: 588 columns, 475 pivots, all 113 survivors of weight <= 9.")

from ast import literal_eval
from pathlib import Path
from flint import fmpz_poly as PZ,fmpz
from math import lcm
from functools import lru_cache
def read(s):
    assert s[:5]==[0,5,113,['z','K','g','u','l'],[0,0,0,0,1]]
    z=s[5][1]
    f=PZ(z[0][1])
    d=PZ(z[1][1])
    assert f.degree()==113 and d==f.derivative() and f.gcd(d).degree()==0
    D=lcm(*(a[1] for a in z[2]))
    assert D and all(D%a[1]==0 for a in z[2])
    den=d*D
    coords=[PZ(a[0][1])*(-D//a[1]) for a in z[2]]


    Z,K,G,U=coords
    assert (Z*K-den*den)//f*f==Z*K-den*den
    return f,[G,U,den*PZ([0,1]),K],den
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
        assert calls<=8000 and p.degree()==113 and p[0]
        s=[sign(i) for i in p if i]
        var=sum(v!=w for v,w in zip(s,s[1:]))
        if not var:
            return
        if var==1 and b and d:
            yield a,b,c,d
            return
        yield from sub(rev(rev(p)(shift)),a,b,a+c,b+d)
        if d==0:
            yield from sub(p(PZ([1,2])),a+c,b+d,2*c,0)
        else:
            yield from sub(p(shift),a+c,b+d,c,d)
    calls=0
    intervals=[*sub(f,0,1,1,0),*sub(f(PZ([0,-1])),0,1,-1,0)]
    assert len(intervals)==25
    return intervals

from joint_six_replay import mulv,sumv,sg,scale,divs,interval
from functools import lru_cache
def evalrows(V,rows,first=False):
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
    if first:
        def terms(row):
            return diff(row,2),diff(row,5),ev(row)
        a,b,c=terms(rows[0])
        d,e,f=terms(rows[2])
        def minor(a,b,c,d):return sumv(mulv(a,d),scale(-1,mulv(b,c)))
        D=minor(a,b,d,e)
        W=divs(minor(b,c,e,f),D)
        B=divs(minor(c,a,f,d),D)
        return evalrows([V[0],V[1],W,V[3],V[4],B],rows)
    M=[[diff(row,j) for j in range(6)] for row in rows[:6]]
    @lru_cache(None)
    def det(cols):
        if not cols:return (1<<192,1<<192)
        return sumv(*(scale((-1)**i,mulv(M[6-len(cols)][j],det(cols[:i]+cols[i+1:])))
                      for i,j in enumerate(cols)))

    return sg(V[0]),sg(V[1]),sg(V[2]),sg(V[5]),sg(ev(rows[6])),sg(det(tuple(range(6))))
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
        G,U,L,k=v
        signs=evalrows([k,U,(0,0),L,G,(0,0)],rows,True)
        ans.append(signs)
    return ans

def tally(ans):
    pos=[j*e*u for k,u,w,b,e,j in ans if k>0]
    assert len(pos)==15 and sum(pos)==7
    print("Real:",len(ans),"positive K:",len(pos),"signed:",sum(pos))
from flint import nmod_poly
def check_rows(f,coords,den,rows,guards):
    @lru_cache(None)
    def mon(m):
        if not any(m):return PZ([1])
        i=next(i for i in range(5) if m[i])
        v=list(m)
        v[i]-=1
        return (coords+[den])[i]*mon(tuple(v))
    def ev(row):
        d=max(sum(m) for m in row)
        return sum((int(c)*mon((*m,d-sum(m))) for m,c in row.items()),PZ())
    for poly in rows:
        val=ev(poly)
        assert val==(val//f)*f
    prime=1000003
    assert all(prime%i for i in range(2,1001))
    def md(v):return nmod_poly([int(c)%prime for c in v],prime)
    assert md(f).degree()==113
    for p in guards:
        assert md(ev(p)).gcd(md(f)).degree()==0
    print("Exact minors and common pivot nonvanishing verified.")

def source():
    k,U,W,L,G,b,s=sp.symbols("k U W L G b s")
    j=sp.Matrix([k/s**4,k*U/s**7,k*W/s**6,k*L/s**6,k*k*G/s**12,b,1/s])
    assert sp.cancel(j.jacobian([k,U,W,L,G,b,s]).det()+k**5/s**37)==0
    assert 344-6*3==326 and 18838+2*13*113==21776


if __name__=="__main__":
    source()
    exclude_regular()
    exclude_g()
    s0,plan,roots=data()
    rows,items,mr=expressions()
    upper_bound(plan,rows)
    f,C,D0=read(s0)
    check_rows(f,C,D0,rows,items)
    tally(evaluate(f,C,D0,roots,mr,512))
