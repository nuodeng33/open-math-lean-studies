"""Bounded finite-field projection of the balanced conic/cubic incidence."""
from functools import lru_cache
from itertools import combinations
from flint import nmod_mpoly_ctx, nmod_poly
from balanced_pade_terminal_model import PRIME, residue


class HighAlgebra:
    def __init__(self, data):
        self.ctx=nmod_mpoly_ctx.get(('B','u','s'),PRIME)
        self.B,self.u,self.s=self.ctx.gens()
        def project(f):
            return self.ctx.from_dict({(e[0],e[2],e[1]):residue(c) for e,c in f.to_dict().items()})
        self.project=project
        self.G=project(data.G)
        self.G*=pow(int(self.G.leading_coefficient()),-1,PRIME)
        raw=project(data.high[0])
        self.h=self.ctx.from_dict({(0,e[1],e[2]):c for e,c in raw.to_dict().items() if e[0]==4})
        assert self.h.degrees()==(0,0,3)
        _,fac=self.h.factor()
        assert len(fac)==1 and fac[0][1]==3 and fac[0][0].degrees()==(0,0,1)
        assert not self.h.subs({2:(-3*pow(2,-1,PRIME))%PRIME})
        self.quartic=self.B**4
        for e,c in raw.to_dict().items():
            if e[0]<4: self.quartic+=c*self.ctx.term(1,e)*self.h**(3-e[0])

    def reduce(self,f):
        if f.degrees()[0]>=4: f=f%self.quartic
        if f.degrees()[1]>=16: f=f%self.G
        return f

    def mul(self,f,g):
        return self.reduce(f*g) if f and g else self.ctx.constant(0)

    @lru_cache(None)
    def denominator(self,i,j):
        return self.reduce(self.h**i*self.u**j)


def angular_rows(data,ring):
    """Assemble polynomial coefficients after clearing only h,u powers."""
    ctx=ring.ctx
    class Frac:
        def __init__(self,z,i=0,j=0):
            self.z,self.i,self.j=z,i,j
        def __add__(a,b):
            if not isinstance(b,Frac): b=Frac(ctx.constant(b))
            i,j=max(a.i,b.i),max(a.j,b.j)
            return Frac(ring.mul(a.z,ring.denominator(i-a.i,j-a.j))
                        +ring.mul(b.z,ring.denominator(i-b.i,j-b.j)),i,j)
        __radd__=__add__
        def __neg__(a):
            return Frac(-a.z,a.i,a.j)
        def __sub__(a,b):
            return a+-b
        def __mul__(a,b):
            if not isinstance(b,Frac): return Frac(a.z*b,a.i,a.j)
            return Frac(ring.mul(a.z,b.z),a.i+b.i,a.j+b.j)
        __rmul__=__mul__
        def __pow__(a,n):
            if n==0: return Frac(ctx.constant(1))
            if n==1: return a
            f=a**(n//2)
            return f*f*a if n%2 else f*f

    zero=Frac(ctx.constant(0))
    b=Frac(ring.B,1)
    u=Frac(ring.u)

    def raw(f):
        return sum((b**e[0]*Frac(ring.s**e[1]*ring.u**e[2])*residue(c)
                    for e,c in f.to_dict().items()),zero)
    v=raw(data.vnum)*Frac(ctx.constant(1),0,1)
    t=raw(data.tnum)*Frac(ctx.constant(1),0,3)
    @lru_cache(None)
    def monomial(e):
        return b**e[0]*Frac(ring.s**e[1]*ring.u**e[2])*v**e[3]*t**e[4]
    def convert(f):
        return sum((monomial(e)*residue(c) for e,c in f.to_dict().items()),zero)

    # Laurent polynomials in the split conic parameter.
    def add(*args):
        out={}
        for f in args:
            for i,c in f.items(): out[i]=out.get(i,zero)+c
        return out
    def scale(f,c):
        return {i:a*c for i,a in f.items()}
    def sub(f,g):
        return add(f,scale(g,-1))
    def mul(f,g):
        out={}
        for i,a in f.items():
            for j,b1 in g.items(): out[i+j]=out.get(i+j,zero)+a*b1
        return out

    d,H,D,h10,h9,r4,r2,r1=map(convert,[data.d,data.H,data.D,data.h[1],data.h[2],
                                     data.base[4],data.base[2],data.base[1]])
    half=pow(2,-1,PRIME)
    tau=d*(4*d*u*v-D*H)
    X=D**2
    p={-1:zero,0:2*d*u*D,1:D}
    q={-1:tau*D,0:2*d*v*D,1:zero}
    j={-1:2*u*tau,0:8*d*u*v-D*H,1:2*v}
    A=add(scale(mul(q,mul(q,q)),b*d),scale(mul(p,mul(p,p)),-3*half*d),
          scale(mul(p,mul(q,q)),h10),scale(mul(q,mul(p,p)),-h9-half*d),
          scale(mul(sub(scale(p,v),scale(q,u)),mul(j,j)),d))
    S4=add({0:X*r4},j)
    S2=add({0:X*r2},scale(j,-3*half),scale(p,2))
    S1=add({0:X*r1},scale(j,-3*half),scale(q,2))
    M=[[convert(c) for c in col] for col in data.cols]
    rhs=list(map(convert,data.rhs))
    even=[add(scale(S4,M[0][i]),scale(S2,M[1][i]),scale(S1,M[2][i]),{0:-X*rhs[i]})
          for i in (1,2,3)]
    odd=[add(mul(j,S2),mul(sub(p,scale(j,5*half)),S4)),
         add(mul(j,S1),mul(sub(q,scale(j,5*half)),S4)),
         add(mul(S2,sub(q,scale(j,3*half))),mul(S1,sub(p,scale(j,3*half))),scale(mul(S4,j),-5*half))]
    L=[sub(scale(even[i],u),scale(even[0],M[3][i+1])) for i in (1,2)]
    Q=[sub(scale(odd[i],u),scale(odd[0],M[3][i+1])) for i in (1,2)]
    cross=sub(mul(Q[0],L[1]),mul(Q[1],L[0]))
    rows=[]
    for f in (A,cross):
        assert min(f)==-3 and max(f)==3
        i,j=max(c.i for c in f.values()),max(c.j for c in f.values())
        rows.append([ring.mul(c.z,ring.denominator(i-c.i,j-c.j))
                     for k in range(-3,4) for c in [f[k]]])
    return rows


def bezout_determinant(ring,a,b):
    """Six-by-six symmetric Bezout matrix, division-free in the high algebra."""
    size=6
    zero=ring.ctx.constant(0)
    matrix=[[zero for _ in range(size)] for _ in range(size)]
    for i in range(size+1):
        for j in range(i):
            val=ring.mul(a[i],b[j])-ring.mul(a[j],b[i])
            for k in range(i-j): matrix[i-1-k][j+k]+=val
    minors={0:ring.ctx.constant(1)}
    for i in range(size):
        nxt={}
        for columns in combinations(range(size),i+1):
            mask=sum(1<<c for c in columns)
            val=zero
            for k,column in enumerate(columns):
                term=ring.mul(minors[mask^(1<<column)],matrix[i][column])
                val=val-term if k%2 else val+term
            nxt[mask]=val
        minors=nxt
    return minors[(1<<size)-1]


def projection(data):
    ring=HighAlgebra(data)
    rows=angular_rows(data,ring)
    det=bezout_determinant(ring,*rows)
    assert det.degrees()[0]<=3
    num=ring.project(data.bnum)*ring.h
    den=ring.project(data.bden)
    dc=det.to_dict()
    out=ring.ctx.constant(0)
    for i in range(4):
        part=ring.ctx.from_dict({(0,e[1],e[2]):c for e,c in dc.items() if e[0]==i})
        out+=(part*num**i*den**(3-i))%ring.G
    out=out%ring.G
    assert out.degrees()==(0,15,3144)
    norm=ring.G.resultant(out,1)
    assert norm.degrees()==(0,0,43430)
    co={e[2]:int(c) for e,c in norm.to_dict().items()}
    poly=nmod_poly([co.get(i,0) for i in range(43431)],PRIME)
    return ring.G,out,poly
