"""An exact five-variable reduction for the centered 20 x 12 chart."""
from fractions import Fraction as Q
from random import Random
from flint import fmpq_mpoly_ctx
from normalize import basis
from six_chart import BASE,BLOCK,CHART,FREE,det3,reconstruct,subsystem


def verify_degrees():
    cap=29
    names=[f"x{i}" for i in FREE]+[f"t{i}" for i in range(2,cap+1)]
    ctx=fmpq_mpoly_ctx.get(names)
    gens=ctx.gens()
    p=[ctx.constant(0)]*25
    for i,var in zip(FREE,gens):p[i]=var
    target=[ctx.constant(1),ctx.constant(0),*gens[len(FREE):],0,0,0]
    _,equations=subsystem(p,target,cap)
    group=(*BLOCK,11)
    # 9 and 13 are independent of x11 and of the later unknowns.
    # 14,15,17 are jointly affine in group and independent of x19.
    # In weight 21 the coefficient of x19 is independent of group.
    for degree,eq in equations.items():
        monomials=eq.to_dict()
        upper=max(2*m[FREE.index(19)]+sum(m[FREE.index(i)] for i in group) for m in monomials)
        expected=0 if degree in (9,13) else 1 if degree in (14,15,17) else 2 if degree==21 else 3
        assert upper<=expected,degree
    print("Universal symbolic bounds checked for all centered-target coefficients through weight 29.")


def cubic_values(target,five):
    vals=[reconstruct(target,[*five,Q(s)])[1] for s in range(4)]
    answer=[]
    for row in zip(*vals):
        a0,a1,a2,a3=row
        c3=(a3-3*a2+3*a1-a0)/6
        c2=(a2-2*a1+a0)/2-3*c3
        c1=a1-a0-c2-c3
        answer.append([a0,c1,c2,c3])
    return answer


def five_residual(target,five):
    arr=cubic_values(target,five)
    chosen=[0,1,3]  # weights 22,23,26
    system=[arr[k][1:] for k in chosen]
    rhs=[-arr[k][0] for k in chosen]
    denom=det3(system)
    if not denom:raise ZeroDivisionError("cubic lift")
    vals=[]
    for j in range(3):
        mat=[row[:] for row in system]
        for k in range(3):mat[k][j]=rhs[k]
        vals.append(det3(mat)/denom)
    x,y,z=vals
    remaining=[y-x*x,z-x*x*x]
    for k in (2,4,5):
        remaining.append(arr[k][0]+sum(a*b for a,b in zip(arr[k][1:],vals)))
    return x,remaining,denom


def witness():
    rng=Random(0)
    p=[Q(rng.randrange(-8,9)) for _ in range(25)]
    p[0]=Q(0)
    target=list(reversed(basis(CHART,p)[-1]))
    five=[p[i] for i in BASE[:-1]]
    x,res,det=five_residual(target,five)
    assert x==p[11] and all(c==0 for c in res)
    print("five variable exact reconstruction:",five,"recovered x11",x,"cubic determinant",det)
    # Exercise the cubic formula on a non-solution with independently chosen target and base.
    target=[Q(1),Q(0)]+[Q(rng.randrange(-11,12)) for _ in range(31)]
    five=[Q(rng.randrange(2,8)) for _ in five]
    coefs=cubic_values(target,five);k=Q(-3,2)
    observed=reconstruct(target,[*five,k])[1]
    assert observed==[sum(c*k**j for j,c in enumerate(a)) for a in coefs]


if __name__=="__main__":
    verify_degrees()
    witness()
