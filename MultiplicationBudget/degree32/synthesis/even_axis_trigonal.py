"""Guard-complete angular coordinates and the plane quartic over three base slots."""
from itertools import combinations
from flint import fmpq, nmod_poly
from even_axis_native import build


def substitute(f, j, value):
    xs = list(f.context().gens())
    xs[j] = value
    return f.compose(*xs)


def cleared(f, j, value, divisor):
    """divisor^deg(f) times evaluation at value/divisor."""
    ring = f.context()
    blocks = {}
    for m,z in f.to_dict().items():
        blocks.setdefault(m[j],{})[m[:j]+(0,)+m[j+1:]] = z
    d = max(blocks,default=0)
    return sum((ring.from_dict(row)*value**k*divisor**(d-k)
                for k,row in blocks.items()),ring.constant(0))


def rows():
    ring, raw = build(None)
    xs = list(ring.gens())
    xs[11] = raw[6].subs({11:0})
    xs[7] = raw[7].compose(*xs).subs({7:0})/2
    f = [raw[i].compose(*xs) for i in (0,8,1,2,3,4,5,9,10,11)]
    v,c,b,a,t,e,l,_,h,s,k,_ = ring.gens()
    head = 8*a+4*s-3
    gamma = -3*b+3*a+fmpq(1,8)
    assert f[1].derivative(10)==gamma and f[7].derivative(6)==-2*gamma
    assert f[1].derivative(0)==f[8].derivative(8)==head/4
    assert f[2].derivative(4)==5*head/2
    shift = list(ring.gens())
    shift[0] = v-3*c/2
    shift[8] = h+(e-12)*c/8
    ff = [p.compose(*shift) for p in f]
    assert [max(0,p.degrees()[1]) for p in ff]==[3,0,1,2,2,3,3,0,0,0]
    assert ff[0].derivative(1).derivative(1).derivative(1)==ring.constant(24)
    assert not ff[0].derivative(4).derivative(4)
    assert ff[0].derivative(4).degrees()[1]<=1
    assert not ff[3].derivative(4).derivative(1)
    assert ff[3].derivative(1).derivative(1)==3*(8*a*e+32*a+e-32*l-12)/16
    for i,p in enumerate(ff):
        weight = max(m[1]+m[0]+m[8]+m[10]+2*m[4] for m in p.to_dict())
        assert weight==[3,1,2,3,3,3,3,0,1,1][i]
        assert all(sum(m[j] for j in (5,6,8))<=1 and m[4]<=1 for m in p.to_dict())
    return ring,f,ff


def plane_charts():
    ring,_,f=rows()
    v,c,b,a,t,e,l,_,h,s,k,_=ring.gens()
    head=8*a+4*s-3
    delta=120*b-120*a-240*s+163
    pencil=f[9]-5*f[8]/2
    assert not pencil.derivative(8)
    pencil=cleared(pencil,0,-f[1].subs({0:0}),head/4)
    for index,other,sign in ((6,5,1),(5,6,-1)):
        linear=cleared(pencil,index,-f[7].subs({index:0}),f[7].derivative(index))
        assert linear.degrees()[10]==linear.degrees()[other]==1 and linear.degrees()[1]==0
        assert linear.derivative(10).derivative(other)==sign*head*delta/256
        if index==6:
            cut=substitute(linear,2,a+2*s-fmpq(163,120))
            coeff=[cut.derivative(10),cut.derivative(5),cut.subs({5:0,10:0})]
            assert all(not p%head for p in coeff)
            q0,q1,q2=[p//head for p in coeff]
            g=q0.resultant(q1,3).gcd(q0.resultant(q2,3))
            assert g/g.leading_coefficient()==(s-fmpq(7,10))**2


def two_failed_pivots():
    ring,f,_=rows()
    v,c,b,a,t,e,l,_,h,s,k,_=ring.gens()
    phi=a*a-a/20+fmpq(39,800)
    def red(p):
        return p%phi
    def inverse(p):
        p=red(p)
        conjugate=red(p.subs({3:0})+(fmpq(1,20)-a)*p.derivative(3))
        norm=red(p*conjugate)
        assert norm and norm.is_constant()
        return conjugate/norm.leading_coefficient()
    g=[substitute(p,2,a+fmpq(1,24)) for p in f]
    assert g[7].derivative(5)==(10*s-7)/32
    q=g[7].subs({9:fmpq(7,10)})
    assert q==10*phi
    g=[red(p.subs({9:fmpq(7,10)})) for p in g]
    vc=red(-g[1].subs({0:0})*inverse(g[1].derivative(0)))
    g=[red(substitute(r,0,vc)) for r in g]
    tc=red(-g[0].subs({4:0})*inverse(g[0].derivative(4)))
    g=[red(substitute(r,4,tc)) for r in g]
    mat=[[r.subs({5:0,6:0,8:0})]+[r.derivative(j) for j in (5,6,8)] for r in g[2:7]]
    def det(m):
        if len(m)==1:
            return m[0][0]
        return red(sum(((-1)**i*q*det([r[:i]+r[i+1:] for r in m[1:]])
                        for i,q in enumerate(m[0])),ring.constant(0)))
    minors=[det([mat[i] for i in ids]) for ids in combinations(range(5),4)]
    assert [p.degrees()[1] for p in minors]==[13,13,14,14,14]
    assert all(int(z.denominator)%13 for q in [vc,tc,*minors] for z in q.to_dict().values())
    fs=[to_univariate(p.subs({3:0}),1,13) for p in minors]
    assert [p.degree() for p in fs]==[13,13,14,14,14]
    assert int(fs[0].resultant(fs[1]))==2


def to_univariate(poly, j, p):
    co=[0]*(int(poly.degrees()[j])+1)
    for m,z in poly.to_dict().items():
        assert all(not e for i,e in enumerate(m) if i!=j)
        co[m[j]]=int(z.numerator)*pow(int(z.denominator),-1,p)%p
    return nmod_poly(co,p)


def model(aa,bb,ss):
    """Specialize the cubic and the four remaining rows, retaining symbols c,k."""
    ring,_,source=rows()
    f=[p.subs({3:fmpq(aa),2:fmpq(bb),9:fmpq(ss)}) for p in source]
    def solve(i,j):
        den=f[i].derivative(j)
        assert den and den.is_constant()
        val=-f[i].subs({j:0})/den.leading_coefficient()
        f[:]=[substitute(p,j,val) for p in f]
        return val
    v0=solve(1,0)
    l=solve(7,6)
    h0=solve(8,8)
    bil=f[9]
    t=solve(2,4)
    m=bil.derivative(5)
    num=-bil.subs({5:0})
    assert m.degrees()[10]==num.degrees()[10]==1 and num.gcd(m).is_constant()
    def lift(r,n):
        d=max(0,int(r.degrees()[5]))
        return cleared(r,5,num,m)*m**(n-d)
    return lift(f[0],1),[lift(f[i],2) for i in (3,4,5,6)],m,(v0,l,h0,t,bil,f)


if __name__=="__main__":
    plane_charts()
    two_failed_pivots()
    print("Every legal angle has a bilinear incidence chart and a genuine monic cubic.")
    print("At simultaneous pivot failure two degree-13 minors have resultant 2 modulo 13.")
