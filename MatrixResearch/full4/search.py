"""Search the universal four-stage assertion. No discovery here is a proof of universality.

python search.py global --seconds 60
python search.py fiber 1 2 3 4 --seconds 10

Requires z3-solver. With python-flint, "eliminate" produces exact bivariate
equations and a univariate resultant for any supplied rational fiber with
a nonzero Cramer pivot.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations
from math import prod
from pathlib import Path
import argparse
import sys


HERE = Path(__file__).resolve().parent
LOCAL_PACKAGES = HERE / ".tools"
if LOCAL_PACKAGES.exists():
    sys.path.insert(0, str(LOCAL_PACKAGES))


def det(a):
    n = len(a)
    return sum((-1) ** sum(p[i] > p[j] for i in range(n) for j in range(i+1,n))
               * prod(a[i][j] for i,j in enumerate(p)) for p in permutations(range(n)))


def normalized_minors(nodes):
    """Principal minors of diag(c) (diag(a)+K), where K_ij = 1/(c_i-c_j)."""
    n = 4
    if len(nodes) != n or any(c <= 0 for c in nodes) or nodes != sorted(set(nodes)):
        raise ValueError("Supply four ascending strictly positive rationals.")
    m = [[nodes[i] / (nodes[i] - nodes[j]) if i != j else Q(0)
          for j in range(n)] for i in range(n)]
    for i,row in enumerate(m):
        row[i] = 1+sum(row)
    return {S: det([[m[i][j] for j in S] for i in S])
            for k in range(1,5) for S in combinations(range(n), k)}


def chart(p):
    for indices in permutations(range(4)):
        a,b,c,d = indices
        def get(*ix):
            return p[tuple(sorted(ix))]
        delta = get(a)*get(b,c,d)-get(d)*get(a,b,c)
        if delta:
            return indices, delta, get
    raise ValueError("No nonzero trace/cubic chart; retain unreduced equations.")


def bivariate(p, y, z, convert):
    perm, delta, get = chart(p)
    i,j,k,l=perm
    def c(*ix):
        return convert(get(*ix))
    yz = y*z
    den = 24*yz**2
    tr = 4-c(j)*y-c(k)*z
    num3 = 96*yz-c(i,j,l)*y-c(i,k,l)*z
    left = den*tr*c(j,k,l)-c(l)*num3
    right = c(i)*num3-den*c(i,j,k)*tr
    main = convert(delta)*den
    pol1 = 24*yz*left*right-main**2
    pol2 = (24*yz*((c(i,j)*y+c(i,k)*z)*left + (c(j,l)*y+c(k,l)*z)*right)
            -main*((6-c(j,k)*yz)*24*yz-c(i,l)))
    return pol1,pol2,left*main,right*main


def zrat(q):
    import z3
    return z3.RealVal(f"{q.numerator}/{q.denominator}")


def simplify(expr):
    import z3
    # This simply normalizes sparse polynomial syntax; no equality result is trusted.
    return z3.simplify(expr, som=True, sort_sums=True)


def test_fiber(nodes,seconds):
    import z3
    p=normalized_minors(nodes)
    assert p[(0,1,2,3)] == 24
    solver=z3.SolverFor("QF_NRA"); solver.set(timeout=1000*seconds)
    ys=z3.Reals("y z")
    p1,p2,left,right=bivariate(p,*ys,zrat)
    solver.add(ys[0]>0,ys[1]>0,simplify(left)>0,simplify(right)>0,
               simplify(p1)==0,simplify(p2)==0)
    r=solver.check()
    print("nodes", [str(c) for c in nodes], "chart", chart(p)[:2], "result", r)
    if r==z3.unknown:
        print("solver:",solver.reason_unknown())
    if r==z3.sat:
        print("two free parameters:", *[solver.model().eval(x).as_decimal(15) for x in ys])


def resultant(nodes):
    from flint import fmpq_mpoly_ctx, fmpq
    p=normalized_minors(nodes)
    ctx=fmpq_mpoly_ctx.get(("y","z"))
    y,z=ctx.gens()
    def convert(a): return fmpq(a.numerator,a.denominator)
    f,g,*_=bivariate(p,y,z,convert)
    def strip(u):
        pairs=list(u.to_dict())
        return u // (y**min(ix[0] for ix in pairs)*z**min(ix[1] for ix in pairs))
    f,g = strip(f),strip(g)
    res=strip(f.resultant(g,"z"))
    print("nodes",list(map(str,nodes)),"chart",chart(p)[:2])
    print("bivariate bidegrees",f.degrees(),g.degrees(),"; eliminant factors",
          [(pol.degrees(),exp) for pol,exp in res.factor()[1]])


def global_search(seconds):
    """The full statement: all node ratios in (0,1), positive diagonal witnesses.

    Eliminate the universally quantified counterexample's diagonal variables
    from determinant coefficient equations. Timeout/unknown is explicitly reported.
    """
    import z3
    r=z3.Reals("r1 r2 r3")
    z=z3.Reals("z0 z1 z2 z3")
    # c = (r1*r2*r3, r2*r3, r3, 1), ascending. A common positive
    # factor r2*r3^3 is removed from the Vandermonde expansion.
    acc=[[] for _ in range(4)]
    for perm in permutations(range(4)):
        sg=(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
        powers=(perm[0],sum(perm[:2])-1,sum(perm[:3])-3)
        mon=sg*prod(v**k for v,k in zip(r,powers) if k)
        for k,c4 in enumerate([4,6,4,1],1):
            elem=sum(prod((1+perm[i])*z[i] for i in S) for S in combinations(range(4),k))
            acc[k-1].append(mon*(elem-c4))
    f=[simplify(sum(terms)) for terms in acc]
    good = z3.And(*(zi>0 for zi in z), *(eq==0 for eq in f))
    bad = z3.And(*(a>0 for a in r), *(a<1 for a in r), z3.ForAll(z, z3.Not(good)))
    # nlsat alone is for quantifier-free problems; use genuine quantifier
    # elimination, bounded in time. The outer free variables are existential.
    solver = z3.Then(z3.Tactic("simplify"),z3.Tactic("qe2"),z3.Tactic("smt")).solver()
    solver.set(timeout=seconds*1000)
    solver.add(bad)
    result=solver.check()
    print("global existential counterexample:",result)
    if result==z3.unknown: print("reason:",solver.reason_unknown())
    if result==z3.sat: print("candidate nodes:",solver.model())


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=["fiber","eliminate","global"])
    parser.add_argument("nodes",nargs="*")
    parser.add_argument("--seconds",type=int,default=20)
    args=parser.parse_args()
    if args.mode=="global": global_search(args.seconds)
    elif args.mode=="eliminate":resultant(list(map(Q,args.nodes)))
    else:test_fiber(list(map(Q,args.nodes)),args.seconds)
