"""Replay either a few fibres or a full identity proof for the two reduced norms at 65521."""
import argparse
import gzip
import json
from pathlib import Path
from flint import nmod_mpoly_ctx,nmod_poly
from even_axis_trigonal import rows, cleared

PRIME=65521


class ExcludedFiber(Exception):
    """A unit pivot or squarefree coordinate chart is unavailable for this b."""


def linear_gcd(A,B,modulus):
    """Return the root of the monic gcd over the finite reduced ring F_p[z]/modulus."""
    while B:
        if len(B)==1:
            raise ExcludedFiber
        inv=unit_inverse(B[-1],modulus)
        A=A[:]
        for j in reversed(range(len(A)-len(B)+1)):
            coeff=(A[j+len(B)-1]*inv)%modulus
            for i in range(len(B)-1):
                A[i+j]=(A[i+j]-coeff*B[i])%modulus
        A=A[:len(B)-1]
        while A and not A[-1]:
            A.pop()
        A,B=B,A
    if len(A)!=2:
        raise ExcludedFiber
    return -A[0]*unit_inverse(A[1],modulus)%modulus


def unit_inverse(h,modulus):
    g,x,_=h.xgcd(modulus)
    if g.degree()!=0:
        raise ExcludedFiber
    return x*pow(int(g[0]),-1,PRIME)%modulus


def native_rows():
    cm=nmod_mpoly_ctx.get(("b","s","k","c","e","v","l","h","t"),PRIME)
    _,_,source=rows()
    ix=(2,9,10,1,5,0,6,8,4)
    def cv(h):
        return cm.from_dict({tuple(m[j] for j in ix):int(v.numerator)*pow(int(v.denominator),-1,PRIME)%PRIME
                             for m,v in h.subs({3:2}).to_dict().items()})
    return [cv(h) for h in source]


def norm_at(source,b):
    cm=source[0].context()
    src=[h.subs({0:b}) for h in source]
    fs=src[:]
    ring=nmod_mpoly_ctx.get(("s","k","c"),PRIME)
    z=cm.gen(1)+4-3*pow(4,-1,PRIME)
    for i,j in ((1,5),(7,6),(8,7),(2,8)):
        d=fs[i].derivative(j)
        if not d:
            raise ExcludedFiber
        n=-fs[i].subs({j:0})
        g=d.gcd(n)
        d,n=d//g,n//g
        for ix,h in enumerate(fs):
            h=cleared(h,j,n,d)
            while h and not h%z:
                h//=z
            fs[ix]=h
    def shrink(h):
        return ring.from_dict({m[1:4]:v for m,v in h.to_dict().items()})
    d=fs[9].derivative(4)
    n=-fs[9].subs({4:0})
    if not d:
        raise ExcludedFiber
    F,B,G=[shrink(cleared(fs[i],4,n,d)) for i in (0,3,4)]
    divisor=shrink(d)**2*shrink(z)**8
    ps=[]
    for i in (0,1,2):
        res=F.resultant(B+i*G,2)
        if not res or res%divisor:
            raise ExcludedFiber
        res//=divisor
        if res.degrees()[1]!=15:
            raise ExcludedFiber
        ps.append(res)
    def univariate(h):
        co=[0]*(int(h.degrees()[0])+1)
        for (a,j,k),v in h.to_dict().items():
            assert j==k==0
            co[a]=int(v)
        return nmod_poly(co,PRIME)
    dets=[univariate(ps[0].resultant(r,1)) for r in ps[1:]]
    if not all(dets):
        raise ExcludedFiber
    common=dets[0].gcd(dets[1])
    repeated=common.gcd(common.derivative())
    squarefree=common//repeated
    Z=squarefree//squarefree.gcd(repeated)
    if Z.degree()!=198 or Z.gcd(nmod_poly([4-3*pow(4,-1,PRIME),1],PRIME)).degree():
        raise ExcludedFiber
    Z*=pow(int(Z[198]),-1,PRIME)
    zero=nmod_poly([],PRIME)
    def k_coefficients(p):
        blocks=[{} for _ in range(int(p.degrees()[1])+1)]
        for (i,j,c),v in p.to_dict().items():
            assert c==0
            blocks[j][i]=int(v)
        return [nmod_poly([y.get(i,0) for i in range(max(y,default=0)+1)],PRIME)%Z for y in blocks]
    k=linear_gcd(k_coefficients(ps[0]),k_coefficients(ps[1]),Z)
    def c_coefficients(p):
        vals=[]
        for j in range(int(p.degrees()[2])+1):
            blk=ring.from_dict({(i,k,0):v for (i,k,c),v in p.to_dict().items() if c==j})
            val=zero
            for h in reversed(k_coefficients(blk)):
                val=(val*k+h)%Z
            vals.append(val)
        return vals
    c=linear_gcd(c_coefficients(F),c_coefficients(B),Z)
    def value(p):
        ans=zero
        for h in reversed(c_coefficients(p)):
            ans=(ans*c+h)%Z
        return ans
    if any(value(p) for p in (F,B,G)):
        raise ExcludedFiber
    s=nmod_poly([0,1],PRIME)
    vals={1:s,2:k,3:c,4:value(shrink(n))*unit_inverse(value(shrink(d)),Z)%Z}
    def read(h):
        ans=zero
        for mon,co in h.to_dict().items():
            v=nmod_poly([int(co)],PRIME)
            for j,n in enumerate(mon):
                if n:
                    v=v*vals[j].pow_mod(int(n),Z)%Z
            ans+=v
        return ans%Z
    for i,j in ((1,5),(7,6),(8,7),(2,8)):
        vals[j]=zero
        vals[j]=(-read(src[i])*unit_inverse(read(src[i].derivative(j)),Z))%Z
    return [int(Z.resultant(read(src[i]))) for i in (5,6)]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true",help="check enough distinct b values to prove the rational identities")
    args=parser.parse_args()
    data=json.loads(gzip.decompress(Path(__file__).with_name("even-axis-third-norms.json.gz").read_bytes()))
    fractions=[tuple(nmod_poly(h,PRIME) for h in pair) for pair in data]
    assert [[a.degree(),b.degree()] for a,b in fractions]==[[1525,552],[1577,554]]
    assert all(num.gcd(den).degree()==0 and num.gcd(num.derivative()).degree()==0 for num,den in fractions)
    assert fractions[0][0].gcd(fractions[1][0]).degree()==0
    assert fractions[1][1]==fractions[0][1]*nmod_poly([5633,57322,1],PRIME)
    source=native_rows()
    wanted=6926 if args.full else 12
    good=0
    for b in range(7300):
        try:
            values=norm_at(source,b)
        except ExcludedFiber:
            continue
        for val,(num,den) in zip(values,fractions):
            assert den(b)!=0 and (int(num(b))-int(den(b))*val)%PRIME==0
        good+=1
        if good==wanted:
            break
    assert good==wanted
    print("Verified",good,"distinct good specializations of both norms.")
    if args.full:
        assert good>5163+1525 and good>5348+1577
        print("Both rational function identities hold in F_65521(b).")


if __name__=="__main__":
    main()
