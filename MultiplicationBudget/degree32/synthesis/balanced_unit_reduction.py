"""Scheme and boundary checks at 8101 for a nonzero half-difference
that becomes zero after specialization. Run balanced_pade_terminal.py
as well for the finite projective low fibres used by the theorem.
"""
from math import isqrt
from flint import nmod_mpoly_ctx
from balanced_pade_axes import numerator
from balanced_pade_boundary import boundary_equations, divide_units, substitute_numerator
from balanced_pade_terminal_model import PRIME, Data, residue


def main():
    p=PRIME
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert pow(2277*pow(20,-1,p)%p,(p-1)//2,p)==p-1
    data=Data()
    ring=nmod_mpoly_ctx.get(("b","s","u","v","t"),p)
    b,s,u,v,t=ring.gens()
    cv=lambda f:ring.from_dict({e:residue(c) for e,c in f.to_dict().items()})
    gaps=list(map(cv,data.gaps))
    F,G=map(cv,data.high)
    curve=cv(data.G)
    denominator=cv(data.bden)
    signed=cv(data.bnum)
    assert curve.factor()[1]==[(curve/curve.leading_coefficient(),1)]
    assert denominator%curve

    # Test the un-divided equations in characteristic p, with no inversion of b.
    m=gaps[0].derivative(3)
    first=[numerator(ring,f,3,-gaps[0].subs({3:0}),m) for f in gaps[1:]]
    den=first[0].derivative(4)
    high=[numerator(ring,f,4,-first[0].subs({4:0}),den) for f in first[1:]]
    assert m==u*pow(3,-1,p) and den==-u**3*pow(18,-1,p)
    assert high==[F,u*G]
    assert F.resultant(G,0)==7325*curve*u**14*(2*s+3)**4
    def leading_b(f):
        d=f.degrees()[0]
        return ring.from_dict({(0,)+e[1:]:z for e,z in f.to_dict().items() if e[0]==d})
    assert not leading_b(F)%(2*s+3)**3 and leading_b(F).degrees()==(0,3,0,0,0)
    exceptional={1:(-3*pow(2,-1,p))%p}
    special=[row.subs(exceptional) for row in (F,G)]
    assert special[0].resultant(special[1],0)
    assert leading_b(special[1])==468*u**3
    for eq in (F,G):
        deg=eq.degrees()[0]
        image=sum((ring.from_dict({(0,)+e[1:]:c})*signed**e[0]*denominator**(deg-e[0])
                   for e,c in eq.to_dict().items()),ring.constant(0))
        assert not image%curve
    print("The characteristic-8101 high curve has no vertical components and generically one b.")

    for idx in (2,3):
        ff=[g.subs({idx:0}) for g in gaps]
        den=ff[0].derivative(0)
        num=-ff[0].subs({0:0})
        assert num.gcd(den).degrees()==(0,0,0,0,0)
        row,solve,last=[numerator(ring,f,0,num,den) for f in ff[1:]]
        if idx==3:
            row,solve=solve,row
        pivot=solve.derivative(4)
        assert not pivot%(ring.gen(5-idx)*(2*s+3)**2) and pivot.degrees()==(0,2,1 if idx==3 else 0,1 if idx==2 else 0,0)
        projected=row.resultant(numerator(ring,last,4,-solve.subs({4:0}),pivot),5-idx)
        projected=divide_units(projected,[2*s+3])
        factors=projected.factor()[1]
        if idx==2:
            assert sorted((f.degrees()[1],e) for f,e in factors)==[(2,2),(4,1),(12,1)]
        else:
            assert sorted((f.degrees()[1],e) for f,e in factors)==[(6,1),(10,1)]
    double=[g.subs({2:0,3:0}) for g in gaps[:3]]
    assert double[0].resultant(double[1],1).gcd(double[0].resultant(double[2],1))==1
    print("The two missing-pivot axes have only even residual degrees, including b=0.")

    # A pole of the scalar part of the twelfth-degree factor has a different limit.
    _,over_q=boundary_equations()
    eq=list(map(cv,over_q))
    pivot=eq[0].derivative(3)
    first=[substitute_numerator(ring,f,3,-eq[0].subs({3:0}),pivot) for f in eq[1:]]
    pivot=first[0].derivative(4)
    surface=[divide_units(substitute_numerator(ring,f,4,-first[0].subs({4:0}),pivot),[b,u])
             for f in first[1:]]
    plane=[divide_units(surface[0].resultant(f,0),[u,2*s+3]) for f in surface[1:]]
    univariate=[plane[0].resultant(f,2) for f in plane[1:]]
    assert [f.degrees()[1] for f in univariate]==[658,858,936]
    assert univariate[0].gcd(univariate[1]).gcd(univariate[2])==1
    spec=[f.subs(exceptional) for f in surface]
    fs=[spec[0].resultant(f,0) for f in spec[1:]]
    assert fs[0].gcd(fs[1]).gcd(fs[2]).gcd(fs[3])==u**8
    print("An unbounded constant shift is excluded on the unit b,u chart already in characteristic 8101.")


if __name__=="__main__":
    main()
