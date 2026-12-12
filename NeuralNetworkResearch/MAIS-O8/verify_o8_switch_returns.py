"""Finite checks for rational, symmetric and zero-slope O8 switching."""
from fractions import Fraction as Q
from math import gcd, log, floor
from verify_o8_bounded_offsets import data, dot, n2, intersect, param_single


def rotation(p, r):
    alpha = Q(p, r)
    g = p-Q(r+1, 2)
    start = Q(1, 2*r)
    x = start
    seen = []
    translations = []
    for _ in range(r):
        translations.append(alpha-int(x > 0))
        x += translations[-1]
        seen.append(x-start)
    assert x == start
    assert sorted(seen) == [Q(i, r) for i in range(p-r, p)]
    assert sum(seen) == g
    j = seen.index(-Q(1, r))+1
    assert (j*p+1) % r == 0
    for y in (start, -start, 2*start, 1-2*start):
        F = lambda u: (u*u-(2*alpha-1)*u)/2
        for c in (alpha, alpha-1):
            assert c*y == F(y+c)-F(y)-alpha*(1-alpha)/2
    return j, translations


def stress(p, r, d):
    # A normalized model with signed third-order errors. This is not GD.
    j, steps = rotation(p, r)
    a = p/r
    g = p-(r+1)/2
    M = 1+1/g
    n0 = floor(log(M)/(r*d))
    k2 = (0.3*d)**2
    def f(x, c):
        return (x+c)/(1-d+k2*c*x)
    y = 0.0
    for step in range(n0*r+j):
        y = f(y, float(steps[step % r]))
    phase = y/((g+1)*d)
    x = 0.213*(g+1)*d
    for i in range(5):
        u = x/((g+1)*d)
        count = 0
        while True:
            sign = int(x > 0)
            c = a-sign
            if abs(c-float(steps[count % r])) > 1e-6:
                break
            x = f(x, c) + (-1 if (count+i)%3 else 1)*d**3
            count += 1
            assert count < r*(n0+100)
        n, rem = divmod(count, r)
        assert rem == j and x > 0
        v = x/((g+1)*d)
        assert 0 < v < 1+10*r*d
        assert abs(v-(M*u+phase+n-n0)) < 40*r*r*d
    return 5


def matmul(A, B):
    return tuple(tuple(sum(a*b for a, b in zip(row, col))
                       for col in zip(*B)) for row in A)


def dyadic():
    total = 0
    for exponent in range(9, 14):
        delta = Q(1, 2**exponent)
        for ratio in (Q(1, 8), Q(2, 3), Q(1)):
            h = delta*ratio
            k = delta*Q(2, 5)
            curvature = delta-h*ratio
            def base(s):
                return ((1-curvature,-h,-s*k/2), (-h,1,0), (-s*k/2,0,1))
            N, plus, minus, t = 1, base(1), base(-1), k/2
            while N*delta <= Q(1,100):
                b0, b1, d = plus[2]
                assert abs((b0+b1*ratio)/t+1) < Q(1, 20)
                assert abs(d-1) < 2*N*delta**2
                assert minus == tuple(tuple(a*(-1 if (i==2) != (j==2) else 1)
                                           for j,a in enumerate(row))
                                     for i,row in enumerate(plus))
                beta = Q(1)/(1-delta)**N
                a = beta-1
                assert N*delta <= a <= 2*N*delta
                assert max(beta*a,beta**2/4-beta*a)+(1+beta)*a/100 < Q(1,4)
                t *= 1-(1-delta)**N
                plus, minus = matmul(minus, plus), matmul(plus, minus)
                N *= 2
                total += 1
    return total


def scan(L):
 D=data(L)
 for X,s,r,t,interval in param_single(L)[0]:
    if s<0: continue
    _,p,c=X
    def ray(e):
        a=r[0]+r[1]*e;b=t[0]+t[1]*e
        return (-p*a-c*b,a,b)
    lo,hi,lc,hc=interval
    probe=(1,3,0)
    a=dot(ray(0),probe)
    band=intersect([(a,dot(ray(1),probe)-a,False),(-lo,1,not lc),(hi,-1,not hc)])
    if band is None:continue
    lo,hi,lc,hc=band
    u=ray((lo+hi)/2)
    J=[(x,y) for x,y in D if dot(u,x)>0]
    assert c<L
    top=sum(y*dot(X,x) for x,y in J if x[2]==L)
    allsum=sum(y*dot(X,x) for x,y in J)
    a=L*top;b=allsum-a;m=n2(X)
    assert 8*m < len(J)**2
    yield X[1:],band,a,b,m,len(J)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rot = 0
    for r in range(3, 81):
        for p in range(1, r):
            if gcd(p,r) == 1 and 2*p >= r+1:
                rotation(p,r)
                rot += 1
    print("Exact rotation words and corrections", rot)
    print("Perturbed normalized returns",
          sum(stress(p,r,d) for p,r in [(3,4),(4,5),(5,7),(6,7),(7,11),(47,62)]
              for d in (1e-4,1e-5)))
    print("Exact dyadic matrix products and sign margins", dyadic())
    for length in (5,6):
        rows = list(scan(length))
        assert len(rows) == {5:2,6:5}[length]
        for X,band,a,b,m,count in rows:
            lo,hi = band[:2]
            assert 1 >= (a/lo+b)/m >= (a/hi+b)/m >= 0
            print(length,X,lo,hi,a,b,m,count)
    print("PASS")
