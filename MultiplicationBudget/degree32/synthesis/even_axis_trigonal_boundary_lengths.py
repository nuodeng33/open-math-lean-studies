"""Local multiplicities 63 (zero head), 18 (two infinite directions) and 468 extraneous sections."""
from functools import reduce
from itertools import permutations
from flint import fmpq
from even_axis_trigonal import rows, cleared
from even_axis_trigonal_pair_mixed import generic_rows
from even_axis_trigonal_pair import pencil, univariate, PRIME


def sylvester_min(a,b):
    values=[]
    for perm in permutations(range(5)):
        terms=[]
        for i,j in enumerate(perm):
            h=a if i<2 else b
            k=j-i if i<2 else j-i+2
            if not 0<=k<len(h):break
            terms.append(h[k])
        if len(terms)==5:values.append(sum(terms))
    return min(values)


def translated_native():
    ring,_,f=rows()
    z,a,b=ring.gen(9),ring.gen(3),ring.gen(2)
    gamma=3*a-3*b+fmpq(1,8)
    star=(96*b*a-48*b+96*a*a-40*a+3)/32
    xs=list(ring.gens());xs[9]=z-2*a+fmpq(3,4);xs[0]+=star
    f=[h.compose(*xs) for h in f]
    for i,j in ((1,10),(7,6),(8,8),(2,4)):
        d=f[i].derivative(j);n=-f[i].subs({j:0})
        common=d.gcd(n);d,n=d//common,n//common
        f=[cleared(h,j,n,d) for h in f]
        for l,h in enumerate(f):
            if h:
                for guard in (z,gamma):
                    while not h%guard:h//=guard
            f[l]=h
    return [f[i] for i in (0,3,4,9)]


def coefficient_jet(h,j,power,weight):
    ring=h.context()
    # New coordinates may introduce Laurent series. Keep the scaled nonzero
    # angular coordinate in register 0 and discard precisely the z power.
    return ring.from_dict({m[:1]+(0,)+m[2:9]+(0,0,0):v for m,v in h.to_dict().items()
                           if m[1]==j and m[9]+weight*m[0]==power})


def ideals_order(h,weight,candidate=None):
    out=[]
    for j in range(int(h.degrees()[1])+1):
        lo=min(m[9]+weight*m[0] for m in h.to_dict() if m[1]==j)
        if candidate is None:out.append(lo);continue
        bound=None
        for p in range(lo,lo+12):
            if bound is not None and p>=bound:break
            b=coefficient_jet(h,j,p,weight)
            if not b:continue
            extra=0
            while not b%candidate:b//=candidate;extra+=1
            bound=p+extra if bound is None else min(bound,p+extra)
        assert bound is not None and bound<lo+12
        out.append(bound)
    return out


def zero_head():
    fs=translated_native()
    ring=fs[0].context();u=ring.gen(0)
    d=fs[3].derivative(5);n=-fs[3].subs({5:0})
    polys=[cleared(h,5,n,d) for h in fs[:3]]
    def budget(weight,angle=None):
        v=[ideals_order(f,weight,angle) for f in polys]
        mixed=[min(a,b) for a,b in zip(v[1],v[2])]
        return v,(sylvester_min(v[0],v[1]),sylvester_min(v[0],mixed))
    # w=z*u.
    v,det=budget(-1)
    assert v==[[-2,-1,1,2],[-1,2,3],[-1,2,3]] and det==(1,1)
    f=coefficient_jet(polys[0],1,-1,-1)
    quad=next(q for q,_ in f.factor()[1] if q.degrees()[0]==2)
    assert quad.degrees()[0]==2 and quad.gcd(quad.derivative(0)).degrees()[0]==0
    assert quad.subs({0:0})
    dlead=coefficient_jet(d,0,0,-1)
    assert quad.gcd(dlead).degrees()[0]==0 and dlead.subs({0:0})
    v,det=budget(-1,quad)
    assert v==[[-1,0,1,2],[1,3,3],[0,2,3]] and det==(7,4)
    # The origin of the w-chart and its first blowup.
    assert budget(0)[1]==(4,4) and budget(1)[1]==(7,7)
    assert ideals_order(d,0)==ideals_order(d,1)==[0]
    # u=z*b. The first nonzero constant coefficient of B is affine in b.
    line=coefficient_jet(polys[1],0,1,1)
    angle=next(q for q,_ in line.factor()[1] if q.degrees()[0]==1)
    v,det=budget(1,angle)
    assert v==[[2,2,2,2],[2,2,3],[2,2,3]] and det==(10,10)
    assert coefficient_jet(d,0,0,1).degrees()[0]==0
    print("Zero-head lower intersections: 2*(6*3)+3*3+3*3+3*3=63.")


def fixed_orders():
    from flint import fmpq_mpoly_ctx
    native=[h.subs({3:2,2:3}) for h in translated_native()]
    d=native[3].derivative(5);n=-native[3].subs({5:0})
    ring=fmpq_mpoly_ctx.get(('z','u','c'));z,u,c=ring.gens()
    def cv(poly):
        return ring.from_dict({(m[9],m[0],m[1]):v for m,v in poly.to_dict().items()})
    F,B,G=[cv(cleared(f,5,n,d)) for f in native[:3]]
    for f in (B,B+G):
        res=F.resultant(f,2)//cv(d)**2
        support=[(int(m[0]),int(m[1])) for m in res.to_dict()]
        assert [min(i+t*j for i,j in support) for t in (-1,0,1)]==[1,4,7]
        chart=res.compose(z,z*u,c)//z**7
        assert any(m[0]==0 for m in chart.to_dict())


def two_infinite_directions():
    fs,_=generic_rows()
    ring=fs[0].context();z=ring.gen(9);c=ring.gen(1)
    # Set j=1/t, c=h/t and read the leading t layer.
    def angular(f):
        deg=max(m[1]+m[10] for m in f.to_dict())
        return deg,ring.from_dict({m[:10]+(0,0):v for m,v in f.to_dict().items() if m[1]+m[10]==deg})
    ang=[angular(h) for h in fs]
    assert [a for a,h in ang]==[3,3,3,1]
    F,B,G,D=[h for _,h in ang]
    assert B.degrees()[1]==G.degrees()[1]==0
    den=D.derivative(5);num=-D.subs({5:0})
    both=B.gcd(G)
    common=cleared(both,5,num,den)
    q=next(h for h,_ in common.factor()[1] if h.degrees()[9]==2)
    # q has two simple roots and all denominators are units at both.
    assert q.gcd(q.derivative(9)).degrees()[9]==0 and q.subs({9:0})
    assert q.gcd(den).degrees()[9]==0
    assert not cleared(B,5,num,den)%q and not cleared(G,5,num,den)%q
    # The quotient by the cubic is locally free of rank three. No
    # separability of its special fiber is required.
    sub={3:2,2:3}
    f=cleared(F,5,num,den).subs(sub)
    q0=q.subs(sub)
    assert q0.degrees()[9]==2 and f.degrees()[1]==3
    assert q0.gcd(f.derivative(1).derivative(1).derivative(1)).degrees()[9]==0
    print("Two rank-three norm vanishing orders give 2*(3*3)=18.")


def false_points():
    p=PRIME;ring,_,pens,_,_=pencil(p)
    def normalize(q):return q*pow(int(q.leading_coefficient()),-1,p)
    N1,N2=[normalize(univariate(pens[0].resultant(f,1),p)) for f in pens[1:3]]
    common=N1.gcd(N2);other=N1//common
    assert other.degree()==468 and not other.gcd(other.derivative()).degree()
    assert not other.gcd(common).degree()
    for h in pens[:2]:
        lead=ring.from_dict({(m[0],0,0):v for m,v in h.to_dict().items() if m[1]==15})
        assert not other.gcd(univariate(lead,p)).degree()
    print("468 simple finite false intersections of the two projection curves.")


if __name__=="__main__":
    zero_head()
    fixed_orders()
    two_infinite_directions()
    false_points()
