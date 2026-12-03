"""Root moment sieve for actual B divisors of a sparse product. Standard library only."""
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt


def order(p,m):
    z=p%m
    for k in range(1,m):
        if z==1:
            return k
        z=z*p%m
    raise ValueError("a unit residue was required")


def norm_sieve():
    # D, D', C and P have degree at most 20. A root-set cardinality s may
    # be smaller than this degree because 0 can occur with multiplicity.
    # Parseval bounds the square of the norm of the power sum at primitive roots.
    p=15413
    assert all(p%j for j in range(2,isqrt(p)+1))
    for m in range(2,33):
        d=order(p,m)
        phi=sum(gcd(i,m)==1 for i in range(1,m+1))
        orbit={pow(p,k,m) for k in range(d)}
        if any(i%m in orbit for i in (2,3,5)):
            continue
        assert p**(2*d)*phi**phi>(m*m//4)**phi
    assert order(p,30)==4 and p**4>124**8
    print("At 15413 the norm or Frobenius excludes a binomial face of every length 1 through 32.")


def split_thirtieth_roots():
    # At 8101, mu_30 already lies in the prime field. Represent a selection as
    # I union (-J), with I,J arbitrary subsets of the same fixed fifteen roots.
    # Only pairs in the same first-moment bucket can have vanishing total trace.
    p,root=8101,1175
    assert pow(root,30,p)==1 and all(pow(root,30//q,p)!=1 for q in (2,3,5))
    data=[(0,0,0,0,0)]
    for i in range(15):
        row=[pow(root,k*i,p) for k in (1,2,3,5)]
        data += [(n+1,*((a+b)%p for a,b in zip(coeff,row))) for n,*coeff in data]
    bins=defaultdict(list)
    for n,t1,t2,t3,t5 in data:
        bins[t1].append((n,t2,t3,t5))
    assert len(data)==32768 and len(bins)==7711
    assert sum(len(s)**2 for s in bins.values())==199894
    for bucket in bins.values():
        for n,x2,x3,x5 in bucket:
            for k,y2,y3,y5 in bucket:
                size=n+k
                prod=(x2+y2)*(x3-y3)%p
                if not prod: continue
                t5=(x5-y5)%p
                if 6<=size<=8: assert (4*t5+5*prod)%p
                if 10<=size<=12: assert (2*t5-5*prod)%p
                if 18<=size<=20: assert (2*t5+5*prod)%p
    for m in (28,31,32):
        ordp=order(p,m)
        phi=sum(gcd(i,m)==1 for i in range(1,m+1))
        assert p**(2*ordp)*phi**phi>(m*m//4)**phi
    print("At 8101 all four circuit factors are excluded for k=0,1,2,4, including the split 30-gon.")


def native_prefix():
    # The second, third and fifth coefficients of the monic factors, in
    # units of A, B, AB. No other coefficient enters the power sums.
    C=(1,1,Fraction(5,2))
    D=(-Fraction(1,2),-Fraction(1,2),-Fraction(1,2))
    P=(C[0]+D[0],C[1]+D[1],C[2]+D[2]+C[0]*D[1]+C[1]*D[0])
    for (v2,v3,v5),m,sign in [(C,4,-1),(D,2,1),(P,2,-1)]:
        p2=-2*v2
        p3=-3*v3
        p5=5*(v2*v3-v5)
        assert m*p5==sign*5*p2*p3
    print("Newton moment identities verified independently for the true octic, twelfth and twentieth factors.")


if __name__=="__main__":
    native_prefix()
    norm_sieve()
    split_thirtieth_roots()
