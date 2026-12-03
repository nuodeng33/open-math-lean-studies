"""Exact missing tail-axis tests and recovery of the true octic from its marked divisor."""
from fractions import Fraction
from math import gcd
from flint import fmpq_mpoly_ctx
from balanced_pade_axes import numerator
from balanced_pade_boundary import boundary_equations, divide_units


def constant_escape_axes():
    C,eq=boundary_equations()
    b,s,u,v,t=C.gens()
    for idx,expected in [(2,(16,30)),(3,(16,29))]:
        f=[g.subs({idx:0}) for g in eq[:5]]
        den=f[0].derivative(0)
        num=-f[0].subs({0:0})
        assert num.gcd(den)==1 and 64*num==240*s*s-160*s-21
        fs=[numerator(C,g,0,num,den) for g in f[1:]]
        if idx==3:
            fs[0],fs[1]=fs[1],fs[0]
        pivot=fs[1].derivative(4)
        vx=C.gen(5-idx)
        unit=vx*(2*s+3)**2
        assert not (pivot%unit) and (pivot//unit).degrees()==(0,0,0,0,0)
        polys=[divide_units(fs[0].resultant(numerator(C,g,4,-fs[1].subs({4:0}),pivot),5-idx),
                            [2*s+3,num]) for g in fs[2:]]
        assert tuple(p.degrees()[1] for p in polys)==expected
        assert polys[0].gcd(polys[1]).degrees()==(0,0,0,0,0)
    double=[g.subs({2:0,3:0}) for g in eq[:3]]
    assert double[0].resultant(double[1],1).gcd(double[0].resultant(double[2],1))==1
    print("Runaway constant excluded also on both geometric missing-gap axes: (16,30), (16,29), both gcd 1.")


def mark_inverse():
    ring=fmpq_mpoly_ctx.get(tuple("A B s d2 d1 t q e4 e2 e1 e0 f4 f2 f1 f0 v8 v6 v5 v4 v3 v2 v1 v0".split()))
    A,B,s,d2,d1,t,q,e4,e2,e1,e0,f4,f2,f1,f0,v8,v6,v5,v4,v3,v2,v1,v0=ring.gens()
    z,o=ring.constant(0),ring.constant(1)
    C=[t,d1,d2,5*A*B/2,s,B,A,z,o]
    D=[v0,v1,v2,v3,v4,v5,v6,-A*B/2,v8,-B/2,-A/2,z,o]
    def add(f,g,sign=1):
        return [(f[j] if j<len(f) else z)+sign*(g[j] if j<len(g) else z) for j in range(max(len(f),len(g)))]
    def mul(f,g):
        out=[z]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):out[i+j]+=a*b
        return out
    def div(f,g):
        rem=f[:];n=len(g)-1
        out=[z]*(len(f)-n)
        for i in reversed(range(len(out))):
            a=rem[i+n];out[i]=a
            for j in range(n):rem[i+j]-=a*g[j]
        return out,rem[:n]
    U=add([q*a for a in C],[e0,e1,e2,z,e4])
    DD=add(D,U,-2)
    S=[f0,f1,f2,z,f4]
    P=add(mul(C,DD),S)
    V,J=div(P,D)
    assert J[11]==-20*A*B*q
    restored=add(V,[z,5*q*B,5*q*A,z,2*q])
    assert restored[1:]==C[1:]
    Cstar=C[:];Cstar[0]=z
    Q,K=div(P,Cstar);H,J=div(Q,Cstar)
    Rm=div(D,Cstar)[1]
    assert H[-1]==o and H[3]==0 and J[7]==0
    for i in (6,5,3):
        assert J[i]==Rm[i] and K[i]==t*J[i]
    print("The marked D determines q and all nonconstant octic slots; the constant column is the true three-slot remainder.")


def fourier_counts():
    # All admissible two-or-more-term supports have one of two elementary
    # root packet behaviours along a suitable one-variable slice.
    from itertools import combinations
    for nterms in (2,3,4):
        for exps in combinations((0,1,2,4),nterms):
            n=32-exps[0]
            k=min(exps[1:])-exps[0]
            d=gcd(k,n)
            assert d in (1,2,4)
            if d!=1:assert all((s-exps[0])%2==0 for s in exps)
            for j in range(1,n//d+1):
                if (k*j+1)%n==0:continue
                x=Fraction(k*j+1,n)-1
                coeff=Fraction(1,n*j)
                for i in range(j-1):
                    coeff*=Fraction(x-i,i+1)
                assert coeff
    print("All eleven low supports with >=2 terms obey the primitive-binomial deformation test.")


if __name__=="__main__":
    constant_escape_axes()
    mark_inverse()
    fourier_counts()
