"""Exact block tests for non-full ramification on odd prime-power covers."""
from math import isqrt

LIMIT=14**7


def prime_divs(k):
    return [p for p in range(2,k+1)
            if k%p==0 and all(p%q for q in range(2,isqrt(p)+1))]


def lift_generator(p,n):
    phi=n//p*(p-1)
    divisors=[p]+prime_divs(p-1)
    for a in range(2,n):
        if a%p and all(pow(a,phi//q,n)!=1 for q in divisors):
            return a
    raise AssertionError((p,n))


def gcdb(x,y):
    while x and y:
        if x<y:
            x,y=y,x
        x^=y<<(x.bit_length()-y.bit_length())
    return x|y


def calc(p,n):
    # n=p^a, a>=2. Print how many residue slices we need modulo s.
    u=(p-1)//2
    s=n//(p*p)
    a=lift_generator(p,n)
    period=p*u
    H=period*s
    assert pow(a,H,n)==n-1
    step=pow(a,s,n)
    kernel=(1<<(p*u))-1
    kernel//= (1<<u)-1
    assert kernel==sum(1<<(i*u) for i in range(p))
    for r in range(s):
        v=pow(a,r,n)
        vec=bytearray(period)
        for j in range(period):
            vec[j]=(v^(v*a%n))&1
            v=v*step%n
        B=int(''.join('1' if b else '0' for b in reversed(vec)),2)
        kernel=gcdb(kernel,B)
        if kernel==1:
            return r+1
    raise AssertionError((p,n,kernel.bit_length()-1))


def main():
    primes=0
    cases=0
    worst=0
    for p in range(3,908,2):
        if any(p%q==0 for q in range(3,isqrt(p)+1,2)):
            continue
        assert pow(2,p-1,p*p)!=1
        primes+=1
        n=p*p
        while n<=LIMIT:
            count=calc(p,n)
            if count>1:
                print('slices',p,n,count,flush=True)
            worst=max(count,worst)
            n*=p
            cases+=1
        if primes%25==0:
            print('through',p,'checked',cases,flush=True)
    print('primes',primes,'powers',cases,'largest slice count',worst)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must stay enabled.')
    main()
