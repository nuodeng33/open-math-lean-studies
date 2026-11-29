"""Locate possible escapes of positive diagonals along one strictly ordered node path."""

from itertools import combinations
from math import prod
from search import det
from flint import fmpq_poly as P, ctx


def path_minors(left,right):
    node=[P([a,b-a]) for a,b in zip(left,right)]
    n=len(node)
    denominator=[]
    numerator=[[P([]) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        denominator.append(prod(node[i]-node[j] for j in range(n) if j!=i))
        for j in range(n):
            if i!=j:
                numerator[i][j]=node[i]*prod(node[i]-node[k] for k in range(n) if k not in (i,j))
        numerator[i][i]=denominator[i]+sum(numerator[i])
    out={}
    for k in range(1,n+1):
        for S in combinations(range(n),k):
            N=det([[numerator[i][j] for j in S] for i in S])
            D=prod(denominator[i] for i in S)
            g=N.gcd(D)
            out[S]=(N//g,D//g)
    return out


def print_critical(left,right):
    from flint import arb_poly
    polys=path_minors(left,right)
    entries=[]
    with ctx.workprec(192):
        for S,(p,d) in polys.items():
            for root,mult in p.complex_roots():
                if not root.imag.is_zero() or root.real<=0 or root.real>=1:continue
                t=root.real
                assert 0<t and t<1
                assert not arb_poly(d.coeffs())(t).contains(0)
                sub=tuple(i+1 for i in S)
                diag=[]
                for i in S:
                    a,b=polys[(i,)]
                    v=arb_poly(a.coeffs())(t)/arb_poly(b.coeffs())(t)
                    diag.append(1 if v>0 else -1 if v<0 else 0)
                entries.append((float(t),sub,diag,p,mult))
    for x,sub,diag,p,mult in sorted(entries):
        print(f"{x:.10f}",sub,"diagonal signs",diag,"multiplicity",mult,
              "integer polynomial",str(p.numer()))


if __name__=="__main__":
    print_critical([1,2,6,7],[1,5,11,71])
