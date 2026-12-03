"""Universal 891 degree bound for the outside resultant, including the coalescing triples."""
from itertools import permutations
from flint import fmpq, nmod_mpoly_ctx
from even_axis_trigonal import rows, cleared


def plane_rows():
    ring,_,f=rows()
    z,a,b=ring.gen(9),ring.gen(3),ring.gen(2)
    gamma=3*a-3*b+fmpq(1,8)
    xs=list(ring.gens())
    xs[9]=z-2*a+fmpq(3,4)
    f=[r.compose(*xs) for r in f]
    for i,j in ((1,0),(7,6),(8,8),(2,4)):
        den=f[i].derivative(j)
        num=-f[i].subs({j:0})
        gcd=den.gcd(num)
        den,num=den//gcd,num//gcd
        test=den
        for unit in (z,gamma):
            while not test%unit:
                test//=unit
        assert test and test.is_constant()
        f=[cleared(r,j,num,den) for r in f]
        for ix,r in enumerate(f):
            for guard in (z,gamma):
                while r and not r%guard:
                    r//=guard
            f[ix]=r
    d=f[9].derivative(5)
    n=-f[9].subs({5:0})
    assert d.gcd(n).is_constant() and d.derivative(10).gcd(d.subs({10:0})).is_constant()
    ans=[]
    for i in (0,3,4):
        h=cleared(f[i],5,n,d)
        for guard in (z,gamma):
            while not h%guard:
                h//=guard
        ans.append(h)
    return ans,d


def face_bound(forms,d,j,hz,hu):
    # Supports of B+lambda*G use a union, valid over the formal pencil base.
    blocks=[]
    weights=lambda m: hz*m[9]+hu*m[j]
    for f in forms:
        blocks.append([max(weights(m) for m in f.to_dict() if m[1]==i)
                       for i in range(int(f.degrees()[1])+1)])
    A,B,G=blocks
    def determinant_bound(low):
        sizes=[]
        for perm in permutations(range(5)):
            cols=[n-i if i<2 else n-i+2 for i,n in enumerate(perm)]
            if all(0<=u<(4 if i<2 else 3) for i,u in enumerate(cols)):
                sizes.append(sum((A if i<2 else low)[u] for i,u in enumerate(cols)))
        return max(sizes)-2*max(map(weights,d.to_dict()))
    return (determinant_bound(B),determinant_bound(list(map(max,zip(B,G)))))


def translated(fs,d):
    R,_,native=rows()
    z,a,b,u=R.gen(9),R.gen(3),R.gen(2),R.gen(0)
    xs=list(R.gens())
    xs[9]=z-2*a+fmpq(3,4)
    xs[0]=u+(96*b*a-48*b+96*a*a-40*a+3)/32
    f=native[1].compose(*xs)
    den=f.derivative(10)
    num=-f.subs({10:0})
    assert num.derivative(0)==-z and num.derivative(9).derivative(9).derivative(9)==R.constant(24)
    assert [g.degrees()[10] for g in fs]==[4,5,5] and d.degrees()[10]==1
    polys=[]
    orders=[]
    for r in [*fs,d]:
        q=cleared(r,10,num,den)
        e=min(m[9] for m in q.to_dict())
        orders.append(e)
        polys.append(q//z**e)
    assert orders==[2,1,1,0]
    return polys[:3],polys[3]


def sample(fs,d,j,divide):
    prime=65521
    R=nmod_mpoly_ctx.get(("z","k","c"),prime)
    def reduce(f):
        out={}
        for m,q in f.to_dict().items():
            key=(m[9],m[j],m[1])
            co=int(q.numerator)*pow(int(q.denominator),-1,prime)*pow(2,m[3],prime)*pow(3,m[2],prime)
            out[key]=(out.get(key,0)+co)%prime
        return R.from_dict(out)
    F,B,G=map(reduce,fs)
    divisor=reduce(d)**2*R.gen(0)**divide
    ret=[]
    for row in (B,B+G):
        res=F.resultant(row,2)
        assert not res%divisor
        ret.append(res//divisor)
    return ret


def main():
    Fs,d=plane_rows()
    # With integer z-exponents, negating z shows the exact common lower power.
    assert face_bound(Fs,d,10,-1,0)==(-8,-8)
    assert face_bound(Fs,d,10,0,1)==(15,15)
    for w,budget in ((1,(45,45)),(2,(45,48)),(3,(57,57))):
        assert tuple(h-8 for h in face_bound(Fs,d,10,1,w))==budget
    p,q=sample(Fs,d,10,8)
    assert all(p[(y,x,0)] for x,y in ((0,45),(12,21),(15,12)))
    assert all(q[(y,x,0)] for x,y in ((0,45),(3,42),(9,30),(15,12)))
    ss,h=translated(Fs,d)
    for w in (-2,0,2):
        # Two powers from F twice, one each from the low row three times
        # remove seven of the eight powers of z.
        assert face_bound(ss,h,0,1,w)==(52+3*w,52+3*w)
    assert all(P[(51,3,0)] for P in sample(ss,h,0,1))
    print("Unshifted pole budget 927. Each pencil has three roots in the same k-disk of order -1.")
    assert 15*12+12*48+3*57-3*3*4==891
    print("The nine pairwise differences save at least 36: generic outer degree at most 891.")


if __name__=="__main__":
    main()
