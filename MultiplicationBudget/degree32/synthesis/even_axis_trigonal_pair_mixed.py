"""Generic four-support bound and the four base directions of the cubic pencil."""
from functools import reduce
from itertools import combinations, permutations
from math import factorial
from flint import fmpq
from even_axis_trigonal import rows, cleared
from residue_upper import certified_hull


def generic_rows():
    ring,_,raw=rows()
    a,b,z,j=ring.gen(3),ring.gen(2),ring.gen(9),ring.gen(10)
    gamma=3*a-3*b+fmpq(1,8)
    xs=list(ring.gens());xs[9]=z-2*a+fmpq(3,4)
    f=[h.compose(*xs) for h in raw]
    # The lost z=0 fiber is checked directly before the birational change.
    axial=[h.subs({9:0}) for h in f]
    for i,k in ((1,10),(7,6)):
        d=axial[i].derivative(k);n=-axial[i].subs({k:0})
        assert d and all(not e for m in d.to_dict() for l,e in enumerate(m) if l not in (2,3))
        axial=[cleared(h,k,n,d) for h in axial]
    t=axial[8].derivative(5)*axial[9]-axial[9].derivative(5)*axial[8]
    assert t and all(not e for m in t.to_dict() for l,e in enumerate(m) if l not in (2,3))
    k0=-f[1].subs({9:0,0:0,10:0})
    assert f[1].derivative(10)==gamma
    f=[cleared(h,10,k0+z*gamma*j,gamma) for h in f]
    for i,k in ((1,0),(7,6),(8,8),(2,4)):
        d=f[i].derivative(k);n=-f[i].subs({k:0})
        gcd=d.gcd(n);d,n=d//gcd,n//gcd
        test=d
        for guard in (z,gamma):
            while not test%guard:test//=guard
        assert test.is_constant() and test
        tmp=[]
        for h in f:
            h=cleared(h,k,n,d)
            if h:
                for guard in (z,gamma):
                    while not h%guard:h//=guard
            tmp.append(h)
        f=tmp
    original=[f[i] for i in (0,3,4,9)]
    assert [h.degrees()[5] for h in original]==[1,2,2,1]
    top=[original[0].derivative(5)]+[h.derivative(5).derivative(5) for h in original[1:3]]
    assert [h.degrees()[1] for h in top]==[2,1,1]
    assert reduce(lambda a,b:a.gcd(b),top).degrees()[1]==1
    xs=list(ring.gens());xs[5]+=16*z
    shifted=[h.compose(*xs) for h in original]
    assert not (shifted[2]-shifted[1])%z
    shifted[2]=(shifted[2]-shifted[1])//z
    return original,shifted


def certify_volume(fs):
    axes=(1,5,9,10)
    shapes=[sorted({tuple(int(m[j]) for j in axes) for m in h.to_dict()}) for h in fs]
    assert all((0,0,0,0) in support for support in shapes)
    print("support sizes",list(map(len,shapes)))
    hulls={};volumes=[];total=0
    for size in range(1,5):
        for ids in combinations(range(4),size):
            if size==1:
                data=shapes[ids[0]]
            else:
                left=hulls[ids[:-1]]
                right=hulls[(ids[-1],)]
                data=[tuple(x+y for x,y in zip(p,q)) for p in left for q in right]
            hulls[ids],vol=certified_hull(data,True)
            volumes.append(vol);total+=(-1)**(4-size)*vol
    assert total==271*factorial(4)
    print("normalized subset volumes",volumes,"mixed bound",total//24)


def exclude_vertical_curves(fs):
    ring=fs[0].context();z=ring.gen(9)
    # The determinant of the bilinear pencil has only four roots away from z=0.
    d=fs[3].derivative(5);n=-fs[3].subs({5:0})
    disc=d.resultant(n,10)
    assert disc.degrees()[9]==5 and not disc%z and (disc//z)%z
    special=[]
    for value in (1,2):
        line=[h.subs({10:value}) for h in fs]
        d,n=line[3].derivative(5),-line[3].subs({5:0})
        q=[cleared(h,5,n,d) for h in line[:2]]
        extrema=[]
        for h in q:
            weights=[[m[9] for m in h.to_dict() if m[1]==j] for j in range(int(h.degrees()[1])+1)]
            extrema.append([(min(w),max(w)) for w in weights])
        terms=[]
        for perm in permutations(range(5)):
            pick=[]
            for i,j in enumerate(perm):
                off=j-i if i<2 else j-i+2
                blocks=extrema[0 if i<2 else 1]
                if not 0<=off<len(blocks):break
                pick.append(blocks[off])
            if len(pick)==5:terms.append((sum(w[0] for w in pick),sum(w[1] for w in pick)))
        assert min(x for x,y in terms)==4 and max(y for x,y in terms)==50
        p,b=[h.subs({3:2,2:3}) for h in q]
        h=p.resultant(b,1)
        assert h.degrees()[9]==50 and not h%(z**4)
        special.append(h//z**4)
    assert special[0].gcd(special[1]).is_constant()
    print("Two degree-46 tests exclude a whole finite j-line at any nonzero z.")


def base_tangents():
    import sympy as S
    from even_axis_trigonal_pair import family, EXCEPTIONAL
    s,c,e=S.symbols('s c e')
    _,reduced,_,d,n,_=family()
    phi=S.Poly(sum(v*s**i for i,v in enumerate(EXCEPTIONAL[2])),s)
    assert phi.is_irreducible
    K=S.QQ.alg_field_from_poly(phi,alias='w')
    powers=[K.unit**i for i in range(25)]
    def specialized(z):
        coeff=[K.zero]*2
        for mon,v in z.to_dict().items():
            coeff[mon[10]]+=S.QQ(int(v.numerator),int(v.denominator))*powers[mon[9]]
        return coeff
    d0,d1=specialized(d);n0,n1=specialized(n)
    assert d1 and n0*d1-n1*d0==K.zero
    j=-d0/d1
    def polynomial(z):
        co={}
        for m,v in z.to_dict().items():
            key=(m[1],m[5])
            co[key]=co.get(key,K.zero)+S.QQ(int(v.numerator),int(v.denominator))*powers[m[9]]*j**int(m[10])
        return S.Poly.from_dict(co,c,e,domain=K)
    F,B,G=(polynomial(reduced[i]) for i in (0,3,4))
    rr=[F.resultant(B+i*G) for i in (0,1,2)]
    assert [h.degree() for h in rr]==[6,6,6]
    assert all(rr[0].gcd(h).degree()==0 for h in rr[1:])
    print("The four nodal base points have relatively prime sextic tangent forms.")


if __name__=="__main__":
    before,after=generic_rows()
    certify_volume(after)
    exclude_vertical_curves(before)
    base_tangents()
