"""Direct checks of the finite 3-power cases and different-count witnesses."""
from math import gcd
from itertools import combinations_with_replacement


def table(n):
    units=[u for u in range(1,n) if gcd(u,n)==1]
    rows=[]
    for t in units:
        for i,j in combinations_with_replacement(range(1,n),2):
            k=(-t-i-j)%n
            if k<j or not k:
                continue
            e=tuple(sorted([t,i,j,k]))
            if t!=next(u for u in e if gcd(u,n)==1):
                continue
            rows.append(e)
    return sorted(set(rows))


def signature(n,e):
    assert sum(e)%n==0 and all(x%n for x in e)
    return tuple(sum(x*y%n for x in e)//n-2 for y in range(1,n) if gcd(y,n)==1)


def counts(n):
    cases={}
    for e in table(n):
        r=sum(gcd(x,n)==1 for x in e)
        a=signature(n,e)
        key=r,tuple(map(abs,a))
        b=cases.setdefault(key,a)
        assert a==b or all(x==-y for x,y in zip(a,b))
    print('same-count check',n,'tuples',len(table(n)),'classes',len(cases))


def witness(n,e,f):
    x,y=signature(n,e),signature(n,f)
    assert all(abs(a)==abs(b) for a,b in zip(x,y))
    assert x!=y and any(a!=-b for a,b in zip(x,y))
    print('different counts',n,e,f,'equal absolute, distinct orientations')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must stay enabled.')
    for n in (9,25,27,49):
        counts(n)
    witness(25,(1,4,6,14),(2,2,5,16))
    witness(27,(2,3,7,15),(1,1,9,16))
