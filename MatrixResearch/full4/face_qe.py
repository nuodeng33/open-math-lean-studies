"""Exact existential boundary test using symmetric node coordinates.

The Hermite matrix of the monic nodal quartic is positive definite exactly
when its four roots are distinct and real. Positive elementary coefficients
then place all roots of P(X) at negative real numbers. A solver 'unknown'
is inconclusive; an 'unsat' requires a separately replayable proof for use
in a theorem.
"""

from itertools import permutations
from boundary import residual_terms
from search import simplify,det
import z3


def solve(support, seconds):
    e=[1]+list(z3.Reals('e1 e2 e3 e4'))
    b=z3.Real('b')
    n=len(support)
    a={v:(b if n==3 and i==1 else 1) for i,v in enumerate(support)}
    # Rescale the polynomial and change the positive node scale so the
    # smallest and largest nonzero monomials both have coefficient one.
    cache={}
    def schur(L):
        if L not in cache:
            part=tuple(reversed([l-i for i,l in enumerate(L)]))
            dual=[sum(x>=i for x in part) for i in range(1,part[0]+1)]
            M=[[e[k] if 0<=k<=4 else 0 for k in (d-i+j for j in range(len(dual)))]
                for i,d in enumerate(dual)]
            cache[L]=det(M)
        return cache[L]
    residual=[0,0,0]
    for (L,S),coeff in residual_terms().items():
        if not set(S)<=set(a):continue
        w=schur(L)
        for j in S:w=w*a[j]
        for j,c in enumerate(coeff):residual[j]+=c*w
    # Newton sums of positive c_i from e_k. Signs conjugate to the
    # corresponding matrix for the negative roots of P(X).
    s=[4]
    for k in range(1,7):
        last=min(k-1,4)
        h=sum((-1)**(j-1)*e[j]*s[k-j] for j in range(1,last+1))
        if k<=4:h+=(-1)**(k-1)*k*e[k]
        s.append(simplify(h) if not isinstance(h,int) else h)
    herm=[det([[s[i+j] for j in range(k)] for i in range(k)]) for k in (2,3,4)]
    solver=z3.SolverFor("QF_NRA");solver.set(timeout=seconds*1000)
    solver.add(*(v>0 for v in e[1:]), b>0,
               *(simplify(v)>0 for v in herm), *(simplify(v)==0 for v in residual))
    result=solver.check()
    print("support",support,"boundary zero:",result,flush=True)
    if result==z3.unknown:print("reason:",solver.reason_unknown(),flush=True)
    if result==z3.sat:print(solver.model(),flush=True)


if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("support",type=int,nargs="+")
    p.add_argument("--seconds",type=int,default=30)
    opts=p.parse_args();solve(tuple(opts.support),opts.seconds)
