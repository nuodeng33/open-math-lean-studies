"""Exact control cases for the same covering at powers of two."""
from itertools import combinations_with_replacement


def normalized(n):
    for b,c in combinations_with_replacement(range(1,n),2):
        d=-(1+b+c)%n
        if d<c:
            continue
        e=1,b,c,d
        if e==min(tuple(sorted(x*pow(a,-1,n)%n for x in e)) for a in e if a%2):
            yield e


def mu(k,e,t):
    return sum(x*t%k for x in e)//k-2


def check(n):
    total=comparisons=nontrivial=0
    for e in normalized(n):
        total+=1
        seen={}
        k=n
        while k>=4 and all(x%k for x in e):
            word=tuple(mu(k,e,t) for t in range(1,k,2))
            if len(set(map(abs,word)))>1:
                nontrivial+=1
                for u in range(1,k,2):
                    row=tuple(word[(u*t%k)//2] for t in range(1,n,2))
                    key=tuple(map(abs,row))
                    if key in seen:
                        comparisons+=1
                        assert row==seen[key] or row==tuple(-x for x in seen[key])
                    seen[key]=row
            k//=2
    print('modulus',n,'normalized',total,'moving levels',nontrivial,
          'matched absolute profiles',comparisons)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must stay enabled.')
    for a in range(2,8):
        check(2**a)
    a=(1,1,4,10)
    b=(2,3,3,8)
    values={(mu(16,a,t),mu(16,b,t)) for t in range(1,16,2)}
    assert all(abs(x)==abs(y) for x,y in values)
    assert (1,1) in values and (1,-1) in values
    print('two different exponent sets at modulus 16:',sorted(values))
