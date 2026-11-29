"""Test a degree-theoretic route on the eigenpolynomial coefficient simplex.

For p(x)=sum_j a_j x^j with a_j>=0, d_i=p(c_i)/p'(c_i) always gives
eigenvalue one. If the other three characteristic constraints never vanish
on the boundary of the positive coefficient simplex, its Brouwer degree is
independent of the positive ordered nodes. This script searches for exact
separating functionals on all proper coefficient supports, using Schur
positivity of every generalized Vandermonde minor.
"""

from collections import defaultdict
from itertools import combinations,permutations
from math import comb,prod
from search import LOCAL_PACKAGES
import z3


def residual_terms():
    data={}
    cols=range(1,5)
    for L in combinations(range(7),4):
        by_a=defaultdict(lambda:[0]*4)
        for perm in permutations(cols):
            ks=tuple(ell-j+2 for ell,j in zip(L,perm))
            if not all(1<=k<=4 for k in ks):continue
            sg=(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
            # ascending lambda coefficients of product(lambda k-j)
            pol=[1]
            for k,j in zip(ks,perm):
                pol=[(-j*x+k*y) for x,y in zip(pol+[0],[0]+pol)]
            for j in range(4):
                by_a[tuple(sorted(ks))][j] += sg*(pol[j]-(-1)**j*comb(4,j)*prod(ks))
        for aa,vec in by_a.items():
            assert sum(vec)==0
            if any(vec):data[L,aa]=vec[:3]
    return data


def separating_vector(rows):
    ws=z3.Reals("w0 w1 w2")
    forms=[sum(x*y for x,y in zip(ws,v)) for v in sorted(set(map(tuple,rows)))]
    solver=z3.SolverFor("QF_LRA")
    solver.add(*(f>=0 for f in forms),sum(forms)>=1)
    r=solver.check()
    return [str(solver.model().eval(w,model_completion=True)) for w in ws] if r==z3.sat else None


if __name__=="__main__":
    data=residual_terms()
    for k in range(1,4):
        for s in combinations(range(1,5),k):
            vectors=[v for (l,aa),v in data.items() if set(aa)<=set(s)]
            print(s,"nonzero vectors",len(vectors),"separator",separating_vector(vectors))
