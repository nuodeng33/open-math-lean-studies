"""Outer-root moments of the leading-plane compactification.

A polynomial supported on a proper subset of a regular m-gon may have several
vanishing power sums. Its coefficient mask is divisible by a product of
cyclotomic polynomials. Only the first m-deg(product) bits need be enumerated.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd


def convolution(a, b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def quotient(f,g):
    assert g[-1]==1
    rem=f[:]
    q=[0]*(len(f)-len(g)+1)
    for i in reversed(range(len(q))):
        q[i]=rem[i+len(g)-1]
        for j,c in enumerate(g):
            rem[i+j]-=q[i]*c
    assert not any(rem)
    return q


def cyclotomic(m,cache):
    if m not in cache:
        row=[-1]+[0]*(m-1)+[1]
        for d in range(1,m):
            if m%d==0:
                row=quotient(row,cyclotomic(d,cache))
        cache[m]=row
    return cache[m]


def allowed(m):
    f=[1]
    for n in sorted({m//gcd(m,j) for j in (1,2,3,5)}):
        f=convolution(f,cyclotomic(n,{}))
    assert f[0]==1
    qlen=m+1-len(f)
    ans=Counter()
    for bits in product(range(2),repeat=qlen):
        row=[0]*m
        for i,b in enumerate(bits):
            z=b-row[i]
            for j,c in enumerate(f):
                row[i+j]+=z*c
        if all(z in (0,1) for z in row) and m-20<=sum(row)<=12:
            period=next(d for d in range(1,m+1) if row[d:]+row[:d]==row)
            ans[(sum(row),m//period)]+=1
    return ans


def main():
    tests={24:{(4,4):6,(6,6):4,(8,8):3,(8,4):12,(10,2):12,
               (12,12):2,(12,6):4,(12,4):18},
           25:{},26:{},27:{(9,9):3},28:{(8,4):21,(12,4):35},
           29:{},30:{(10,10):3,(12,6):10},31:{},32:{(12,4):56}}
    for m,expected in tests.items():
        assert allowed(m)==expected
    for k in (8,12):
        w=Fraction(k,28)
        assert 3*w!=1
    print("At a 28-root leading edge exactly 21 eight-root and 35 twelve-root masks remain.")
    print("All consist of complete quartets. Rows 2,3,5 then contradict the independent leading target ratio.")


if __name__=="__main__":
    main()
