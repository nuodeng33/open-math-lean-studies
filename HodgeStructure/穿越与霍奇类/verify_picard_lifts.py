"""Exact finite calculations in notes 60–61; pure Python, no external data.

The logarithm and mixed-characteristic lifting arguments require the
geometric proofs. This program checks the arithmetic, not those arguments.
"""
from math import comb, isqrt

EXPECTED = {
    7:(4,50,866),11:(2,20,44),13:(2,13,61),17:(2,33,105),
    19:(2,10,130),23:(1,2,8),29:(2,15,303),41:(2,5,605),
    43:(2,18,666),47:(2,3,795),71:(2,215,1823),79:(2,15,2247),
    107:(2,18,4122)
}


def factval(n,p):
    s=0
    while n:
        n//=p
        s+=n
    return s


def carries(terms,p):
    terms=list(terms)
    count=carry=0
    while any(terms) or carry:
        carry=(carry+sum(i%p for i in terms))//p
        count+=carry
        terms=[i//p for i in terms]
    return count


def valuations(p,h):
    n=p**h-1
    result={}
    for j in range(n//6+1):
        a,ra=divmod(n-6*j,5)
        b,rb=divmod(n-a,5)
        d,rd=divmod(n-b,6)
        if ra or rb or rd:
            continue
        assert 6*j+5*a==5*b+a==6*d+b==n
        terms=(j,a,b,d)
        assert sum(terms)==n//2
        v=factval(n//2,p)-sum(factval(t,p) for t in terms)
        assert v==carries(terms,p)
        mult=comb(n//2,j)*comb(n//2-j,a)*comb(b+d,b)
        assert mult%p**v==0 and mult%p**(v+1)!=0
        result[j]=v
    assert sorted(result)==list(range((-9*n)%25,n//6+1,25))
    return result


def examine(p):
    for h in range(1,5):
        vals=valuations(p,h)
        assert all(v>=h-1 for v in vals.values())
        j=min((j for j,v in vals.items() if v==h-1),default=None)
        if j is None:
            continue
        q=p**h
        assert j<9*q
        bound, rem=divmod(9*(q-1)+j,25)
        assert rem==0
        w=9
        for r in range(1,6):
            nxt=q*w+j
            assert nxt<2*w*q and nxt-w==25*bound*q**(r-1)
            w=nxt
        return h,j,bound
    raise AssertionError(p)


def main():
    # In Y=uX-u^5W the u^5 term cancels exactly and X^4 W^2 gives -5u^9.
    exponents={5+4*k:(-1)**k*comb(5,k) for k in range(6)}
    exponents[5]-=1
    assert sorted((v,a) for v,a in exponents.items() if a)[0]==(9,-5)
    primes=[p for p in range(7,149) if all(p%i for i in range(2,isqrt(p)+1))]
    assert set(EXPECTED)<=set(primes)
    for p in primes:
        h,j,a=examine(p)
        assert (h,j,a)==EXPECTED.get(p,(1,(-9*(p-1))%25,(9*(p-1)+24)//25))
        assert a>=8 and (a==8)==(p==23)
        if p in EXPECTED:
            print("p=%3d  h=%d  j=%3d  A=%4d"%(p,h,j,a))
    # The forward infinite tail follows by the inequality below, not sampling.
    assert 149-1>=6*24
    assert [8*23**k for k in range(3)]==[8,184,4232]
    print("finite prime cases:",len(primes),"maximum exponent residue 24")
    print("PASS")


if __name__=="__main__":
    main()
