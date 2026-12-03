"""Both octic gap coordinates vanish, with a nonzero balanced half-difference."""
from flint import fmpq_mpoly_ctx
from balanced_pade_boundary import divide_units


def equations():
    C=fmpq_mpoly_ctx.get(("s","q","i","b","a"))
    s,q,inv,b,a=C.gens()
    one,zero=C.constant(1),C.constant(0)
    unit=q*inv-1
    def norm(f):return f%unit
    def times(z,f):return [norm(z*c) for c in f]
    def add(*ff):return [sum((f[i] for f in ff if i<len(f)),zero) for i in range(max(map(len,ff)))]
    def product(x,y,i,j):return x*y*(b if i%2 and j%2 else one)
    def mul(f,g):
        out=[zero]*(len(f)+len(g)-1)
        for i,h in enumerate(f):
            for j,c in enumerate(g):out[i+j]+=product(h,c,i,j)
        return list(map(norm,out))
    def div(f,g):
        rem=f[:];n=len(g)-1
        quo=[zero]*(len(f)-n)
        for i in reversed(range(len(quo))):
            c=rem.pop();quo[i]=c
            for j in range(n):rem[i+j]=norm(rem[i+j]-product(c,g[j],i,j))
        return quo,rem
    def series(f,g,n,square=False):
        p=[one]
        for k in range(1,n+1):
            den=p if square else g
            c=(f[k] if k<len(f) else zero)-sum((product(den[j],p[k-j],j,k-j) for j in range(1,min(k+1,len(den)))),zero)
            p.append(norm(c/2 if square else c))
        return p
    cv=[one,zero,one,one,s,5*one/2,-35*one/24+5*s/2+5*b/4,15*one/8+5*s/2,zero]
    xn=[zero]*32+[one]
    W=series(series(xn[::-1],cv,17),[],17,True)
    T=series(W,cv,17)
    assert T[6]==T[7]==0
    H=series(mul(cv,cv),W,17)
    gap=W[13]+5*q*q
    assert gap.derivative(3)==-5*(2*s+3)/8
    denom=gap.derivative(3); num=-gap.subs({3:0})
    cc=cv[::-1]
    base=add(W[:13][::-1],times(q,cc),times(q*q/2,H[:5][::-1]))
    V,_=div(xn,mul(base,base))
    M,_=div(base,V)
    y=norm((-W[14]-q*q*H[6]/2)*inv)
    z=norm((-W[15]-q*q*H[7]/2)*inv)
    def low(c):
        D=add(base,times(a,M),[c,z,y])
        _,r=div(xn,D)
        return [norm(r[j]-(V[j]*r[8] if j<len(V) else zero)) for j in (11,10,9,7,6,5,3)]
    r=low(zero);m=[norm(v-w) for v,w in zip(low(one),r)]
    assert m[0]==20*q
    return C,num,denom,[norm((m[0]*v-r[0]*w)*q**8) for v,w in zip(r[1:],m[1:])]


def native():
    ctx,num,den,rr=equations()
    s,q,inv,b,a=ctx.gens()
    small=fmpq_mpoly_ctx.get(("s","q","a"))
    def lift(f):return small.from_dict({(j,k,m):v for (j,k,i,l,m),v in f.to_dict().items()})
    rows=[]
    for f in rr:
        assert f.degrees()[2]==0
        d=f.degrees()[3]
        cn=[ctx.from_dict({(j,k,0,0,m):v for (j,k,i,l,m),v in f.to_dict().items() if l==h}) for h in range(d+1)]
        F=divide_units(sum((v*num**h*den**(d-h) for h,v in enumerate(cn)),ctx.constant(0)),[q,den])
        rows.append(lift(F))
    return small,rows


def main():
    from flint import nmod_mpoly_ctx
    from balanced_pade_boundary import resultant_upper
    R,rr=native()
    s,q,a=R.gens()
    def plane(i,j):
        return divide_units(rr[i].resultant(rr[j],2),[q,2*s+3])
    assert [f.degrees()[2] for f in rr]==[1,1,2,3,3,3]
    R3=fmpq_mpoly_ctx.get(("pad","s","q"))
    pad=lambda f:R3.from_dict({(0,j,k):c for (j,k,i),c in f.to_dict().items()})
    p=65521
    P=nmod_mpoly_ctx.get(("s","q"),p)
    def red(c):
        return int(c.numerator)*pow(int(c.denominator),-1,p)%p
    mod=lambda f:P.from_dict({(j,k):red(c) for (j,k,i),c in f.to_dict().items()})
    first=plane(0,1);mf=mod(first)
    assert mf.degrees()==first.degrees()[:2]
    common=None
    for pair,expected in [((0,2),584),((1,2),578),((0,3),822)]:
        other=plane(*pair)
        mm=mod(other)
        assert mm.degrees()==other.degrees()[:2]
        assert resultant_upper(pad(first),pad(other))==expected
        res=mf.resultant(mm,1)
        assert res.degrees()==(expected,0)
        common=common.gcd(res) if common is not None else res
    special=P.gen(0)+pow(2,-1,p)*3
    assert common==special**208

    # A second integral elimination does not invert the s-pivot. All
    # common solutions, even on its zero locus, satisfy both norms.
    C,num,den,raw=equations()
    Q=fmpq_mpoly_ctx.get(("q","s","b","a"))
    q,s,b,a=Q.gens()
    def lift(f):
        assert f.degrees()[2]<=0
        return Q.from_dict({(k,j,l,m):v for (j,k,i,l,m),v in f.to_dict().items()})
    gap=lift(den*C.gen(3)-num)/5
    base=gap-q*q
    assert not base.derivative(0)
    rr=[divide_units(lift(f)%gap,[base]) for f in raw]
    uni=[]
    F=nmod_mpoly_ctx.get(("b",),p)
    sval=-3*pow(2,-1,p)%p
    for pair,deg in [((0,1),16),((0,2),26)]:
        i,j=pair
        eq=divide_units(rr[i].resultant(rr[j],3)%gap,[base])
        c0=eq.subs({0:0});c1=eq.derivative(0)
        norm=divide_units(c0*c0+base*c1*c1,[base,b])
        assert norm.degrees()[2]==deg
        h=F.constant(0)
        for (k,l,m,n),c in norm.to_dict().items():
            assert k==0 and n==0
            h+=F.gen(0)**m*(red(c)*pow(sval,l,p)%p)
        assert h.degrees()==(deg,)
        uni.append(h)
    assert uni[0].gcd(uni[1]).degrees()==(0,)
    print("First projection: exact degrees 584,578,822 and sole common modular root 2s+3=0.")
    print("Second projection: the two norms retain degrees 16 and 26 at that root, with gcd 1.")


if __name__=="__main__":
    main()
