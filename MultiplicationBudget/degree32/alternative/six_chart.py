"""Compress a generic centered monic degree-32 fibre to six real unknowns.

Original coordinates are zero based in the 25-parameter normalized chart.
The six residuals are valid on a principal open set; this parametrization
does not decide whether every real target admits a real point.
"""
from fractions import Fraction as Q
from random import Random
from normalize import CHARTS, shape, weights
from eliminate import inverse_series_chart


CHART="20x12"
WS, WT=weights(CHART)
PIV={}
for j,deg in enumerate(WS):
    if deg in WT:
        c=shape(CHART,[int(i==j) for i in range(25)])[WT.index(deg)]
        if c:
            PIV[deg]=j,c
FREE=sorted(set(range(25))-{j for j,_ in PIV.values()})
BASE=(1,2,5,6,12,11)
BLOCK=(9,10,20)
EARLY=(9,13,14,15,17,21)
LATE=(22,23,25,26,27,29)


def subsystem(source,target,until=29):
    p=source[:]
    eq={}
    for deg in WT:
        if deg>until:break
        r=inverse_series_chart(CHART,p,deg,target)
        if deg in PIV:
            j,c=PIV[deg]
            if isinstance(r,int):
                r=Q(r)
            p[j]=-r/c
        else:
            eq[deg]=r
    return p,eq


def det3(M):
    (a,b,c),(d,e,f),(g,h,i)=M
    return a*(e*i-h*f)-b*(d*i-f*g)+c*(d*h-e*g)


def reconstruct(target, base):
    target=list(map(Q,target))
    p=[Q(0)]*25
    for i,x in zip(BASE,base):p[i]=Q(x)
    guards=[]
    def solve_one(index,deg):
        r0=subsystem(p,target,deg)[1][deg]
        p[index]=Q(1)
        slope=subsystem(p,target,deg)[1][deg]-r0
        guards.append(slope)
        if not slope:raise ZeroDivisionError(index)
        p[index]=-r0/slope
    solve_one(15,9)
    solve_one(4,13)
    dims=(14,15,17)
    q=subsystem(p,target,17)[1]
    rhs=[-q[r] for r in dims]
    cols=[]
    for j in BLOCK:
        p[j]=Q(1)
        temp=subsystem(p,target,17)[1]
        cols.append([temp[r]-q[r] for r in dims])
        p[j]=Q(0)
    det=det3(cols) # determinant equals that of its transpose
    guards.append(det)
    if not det:raise ZeroDivisionError(BLOCK)
    for ii,j in enumerate(BLOCK):
        replace=cols[:]
        replace[ii]=rhs
        p[j]=det3(replace)/det
    solve_one(19,21)
    program,e=subsystem(p,target)
    assert all(e[i]==0 for i in EARLY)
    return program,[e[i] for i in LATE],guards


def verify_structure():
    """Exact identity check over Q for all centered targets and all free parameters."""
    from flint import fmpq_mpoly_ctx
    names=[f"x{i}" for i in FREE]+[f"t{i}" for i in range(2,22)]
    ctx=fmpq_mpoly_ctx.get(names)
    gs=ctx.gens()
    s=[ctx.constant(0)]*25
    for i,var in zip(FREE,gs):s[i]=var
    target=[ctx.constant(1),ctx.constant(0)]+list(gs[len(FREE):])+[ctx.constant(0)]*11
    _,e=subsystem(s,target,21)
    specs=[(9,(15,),(4,*BLOCK,19)),(13,(4,),(*BLOCK,19)),
           *((d,BLOCK,(19,)) for d in (14,15,17)),(21,(19,),())]
    for deg,linear,absent in specs:
        L=[FREE.index(i) for i in linear]
        A=[FREE.index(i) for i in absent]
        monomials=e[deg].to_dict()
        assert all(sum(m[j] for j in L)<=1 and all(m[j]==0 for j in A) for m in monomials)
        print("weight",deg,"symbolically verified over Q;",len(monomials),"monomials")


def exact_witness():
    # An exact regular base for the rational six-variable reconstruction.
    rng=Random(0); p=[Q(rng.randrange(-8,9)) for i in range(25)];p[0]=Q(0)
    # Use the raw monic polynomial, whose free output coefficients happen to
    # vanish in this representation. The coefficient vector is still generic
    # enough to witness all four guards nonzero.
    from normalize import basis
    target=list(reversed(basis(CHART,p)[-1]))
    gen,res,guards=reconstruct(target,[p[i] for i in BASE])
    assert gen==p and res==[0]*6
    print("exact rational inverse check: seed=0, guards =",[str(g) for g in guards])


if __name__=="__main__":
    verify_structure()
    exact_witness()
