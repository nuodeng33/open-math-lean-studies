"""Exact compressed degree-32 charts and their dilation weights."""
from collections import Counter
from fractions import Fraction
from math import prod
from random import Random


CHARTS = {
    "20x12": ((0,1,2,4,8,12,20,32), ((4,3),(5,4),(6,5))),
    "16x16_12x4": ((0,1,2,4,8,12,16,32), ((4,3),(5,3),(6,6))),
    "16x16_8x8": ((0,1,2,4,8,12,16,32), ((4,3),(4,4),(6,6))),
    "24x8": ((0,1,2,4,8,12,24,32), ((4,3),(5,5),(6,4))),
}


def mono(d):
    return [int(i==d) for i in range(33)]


def addscaled(a,b,c):
    return [x+c*y for x,y in zip(a,b)]


def multiply(a,b):
    c=[0]*33
    for j,x in enumerate(a):
        if x:
            for k,y in enumerate(b[:33-j]):
                if y:
                    c[j+k]+=x*y
    return c


def weights(chart):
    degrees,stages=CHARTS[chart]
    source=[1,2,3,5]+[degrees[h]-degrees[j] for pair in stages for h in pair for j in range(1,h)]
    target=sorted(32-k for k in range(32) if k not in degrees)
    return source,target


def basis(chart, par, reduced=True):
    _,stages=CHARTS[chart]
    p=[mono(i) for i in range(3)]
    g=par[0]
    p.append(addscaled(mono(4),mono(3),g))
    if reduced:
        U,V,K=par[1:4]
        row=multiply(p[3],p[3])
        for d,v in [(6,U),(5,V+g*U),(3,K)]:
            row[d]+=v
        p.append(row)
        k=4
    else:
        b,a,d,c=par[1:5]
        p.append(multiply(addscaled(addscaled(p[3],p[2],a),p[1],b),
                          addscaled(addscaled(p[3],p[2],c),p[1],d)))
        k=5
    for heads in stages:
        factors=[]
        for h in heads:
            row=p[h][:]
            for j in range(1,h):
                row=addscaled(row,p[j],par[k])
                k+=1
            factors.append(row)
        p.append(multiply(*factors))
    assert k==len(par)
    return p


def compress(chart,raw):
    _,stages=CHARTS[chart]
    g,b,a,d,c=raw[:5]
    U,V=a+c,b+d
    shift4=a*c+g*V
    shift2=b*d
    K=a*d+b*c-g*shift4
    reduced=[g,U,V,K]
    k=5
    for pair in stages:
        for h in pair:
            coeff=raw[k:k+h-1]
            k+=h-1
            if h>=4:
                coeff=coeff[:]
                scale=1 if h==4 else coeff[3]
                coeff[1]+=shift2*scale
                coeff[2]+=shift4*scale
            reduced+=coeff
    return reduced


def shape(chart,par,reduced=True):
    degrees,_=CHARTS[chart]
    ps=basis(chart,par,reduced)
    rem=ps[-1][:]
    for d,p in reversed(list(zip(degrees[:-1],ps[:-1]))):
        rem=addscaled(rem,p,-rem[d])
    return [rem[32-w] for w in weights(chart)[1]]


def check():
    rng=Random(3206)
    for chart in CHARTS:
        sw,tw=weights(chart)
        assert len(sw)==len(tw)==25 and 13 not in sw and 13 in tw
        for _ in range(12):
            raw=[rng.randrange(-3,4) for _ in range(26)]
            z=compress(chart,raw)
            r=shape(chart,z)
            assert r==shape(chart,raw,False)
            assert basis(chart,z)[5:]==basis(chart,raw,False)[5:]
            scale=rng.choice((-3,-2,2,3))
            assert shape(chart,[v*scale**w for w,v in zip(sw,z)])==[v*scale**w for w,v in zip(tw,r)]
        print(chart,"weighted quotient",Fraction(prod(tw),prod(sw)),
              "absent source degrees",sorted(set(tw)-set(sw)),
              "residual free weights",sorted((Counter(sw)-Counter(tw)).elements()))


if __name__=='__main__':
    check()
