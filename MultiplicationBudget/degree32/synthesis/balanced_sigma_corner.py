"""Exact fifth-order obstruction on the simultaneous b=q=0 high corner."""
from functools import lru_cache
from itertools import permutations
from math import comb

from flint import fmpq_mpoly_ctx, fmpq_poly, nmod_poly

from balanced_pade_axes import coefficients
from balanced_sigma_general_projection import projections
from balanced_unit_sigma_axes import axes

PRIME = 8101
ORDER = 5
POLY = fmpq_poly
ZERO = POLY()
ONE = POLY([1])


def determinant(matrix, modulus):
    out=ZERO
    for perm in permutations(range(len(matrix))):
        inversions=sum(perm[i]>perm[j] for i in range(len(perm)) for j in range(i+1,len(perm)))
        term=POLY([(-1)**inversions])
        for i,j in enumerate(perm):
            term=(term*matrix[i][j])%modulus
        out+=term
    return out%modulus


def mod8101(poly):
    return nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,PRIME)%PRIME for c in poly.coeffs()],PRIME)


def inverse(g, modulus):
    gcd, inverse, _=g.xgcd(modulus)
    assert gcd==1 and mod8101(g).gcd(mod8101(modulus))==1
    return inverse%modulus


def high_residue(quadratic,cubic,simple_infinity=False):
    plane=fmpq_mpoly_ctx.get(("s","u"))
    def origin(f):
        return plane.from_dict({(k[1],k[2]):c for k,c in f.subs({0:0,3:0}).to_dict().items()})
    def s_coeff(h,j):
        D=h.to_dict()
        return POLY([D.get((j,i),0) for i in range(max((k[1] for k in D if k[0]==j),default=0)+1)])
    e,h=origin(quadratic),origin(cubic)
    modulus=s_coeff(e.resultant(h,0),0)
    modulus=modulus/modulus.leading_coefficient()
    if simple_infinity:
        quartic=POLY([-1035,450,4101,-560,80])/80
        assert modulus==quartic*(POLY([-5,8])/8)**2
        modulus=quartic
    linear=h%(e/e.leading_coefficient())
    assert linear.degrees()[0]==1
    pm=mod8101(modulus)
    assert pm.degree()==(4 if simple_infinity else 6) and pm.gcd(pm.derivative())==1
    s=(-s_coeff(linear,0)*inverse(s_coeff(linear,1),modulus))%modulus
    return modulus,s,POLY([0,1])


def raw_low():
    ctx,_,_,rows=axes(None,raw=True)
    def rescale(f,shift):
        D={}
        for k,c in f.to_dict().items():
            power=k[0]-2*k[5]-k[6]+shift
            assert power>=0
            D[(power,0,k[2],k[3],k[4],k[5],k[6])]=c
        return ctx.from_dict(D)
    native=[rescale(f,-1 if i<3 else 1) for i,f in enumerate(rows)]
    mixed=native[2]-native[1]-native[0]
    after,rem=divmod(mixed,ctx.gen(0))
    assert not rem
    q,_,b,s,u,a,x=ctx.gens()
    v=(30*s+5*b-10)/8-u
    assert {e[5:] for e in native[0].to_dict() if sum(e[5:])>=3}=={(0,3)}
    assert max(sum(e[5:]) for e in native[3].to_dict())==3
    assert native[0].derivative(6).derivative(6).derivative(6)/6 == -4*u**2*v
    assert native[3].derivative(5).derivative(5).derivative(5)/6 == 80
    assert native[3].subs({0:0,2:0})==80*a**3
    _,gaps=coefficients()
    def origin(g):
        return sum((c*s**e[1]*u**e[2]*v.subs({2:0})**e[3]
                    for e,c in g.subs({0:0,4:0}).to_dict().items()),ctx.constant(0))
    Y=x*u-origin(gaps[1])
    Z=x*v.subs({2:0})-origin(gaps[2])
    assert native[0].subs({0:0,2:0,5:0})==-4*Y**2*Z
    assert native[1].subs({0:0,2:0,5:0})==-4*Y*Z**2
    return native,after


class Jet:
    """A Taylor table with q of order one and five coordinate increments of order two."""
    def __init__(self, modulus,s,u,x):
        self.modulus=modulus
        self.centres=(s,u,x)

    @lru_cache(None)
    def powers(self,i,n):
        return self.centres[i]**n%self.modulus

    @lru_cache(None)
    def base(self,i,j,k):
        return self.powers(0,i)*self.powers(1,j)*self.powers(2,k)%self.modulus

    def table(self, terms):
        """Input exponents are those of q,b,s,u,a,x. Output indices are q,s-s0,u-u0,b,a,x-x0."""
        tab={}
        for (d,b,s,u,a,x),value in terms:
            available=(ORDER-d)//2-b-a
            if available<0:
                continue
            for i in range(min(s,available)+1):
                for j in range(min(u,available-i)+1):
                    for k in range(min(x,available-i-j)+1):
                        key=(d,i,j,b,a,k)
                        v=self.base(s-i,u-j,x-k)*(value*comb(s,i)*comb(u,j)*comb(x,k))
                        tab[key]=tab.get(key,ZERO)+v
        return {k:v%self.modulus for k,v in tab.items() if v}

    def coefficient(self,tab,coords,n):
        @lru_cache(None)
        def product(exponents,n):
            if not any(exponents):
                return ONE if n==0 else ZERO
            if 2*sum(exponents)>n:
                return ZERO
            i=next(i for i,e in enumerate(exponents) if e)
            smaller=list(exponents)
            smaller[i]-=1
            return sum((coords[i][j]*product(tuple(smaller),n-j) for j in range(2,n+1)),
                       ZERO)%self.modulus
        return sum((c*product(k[1:],n-k[0]) for k,c in tab.items() if k[0]<=n),
                   ZERO)%self.modulus

    def solve(self,tables,columns,coords):
        n=len(columns)
        deriv=[[row.get((0,)+tuple(int(k==j) for k in range(5)),ZERO) for j in columns] for row in tables]
        inv=inverse(determinant(deriv,self.modulus),self.modulus)
        for row in tables:
            assert row.get((0,0,0,0,0,0),ZERO)==0
            assert row.get((1,0,0,0,0,0),ZERO)==0
        for degree in range(2,ORDER+1):
            residues=[-self.coefficient(row,coords,degree) for row in tables]
            updates=[]
            for j in range(n):
                mat=[r[:j]+[residues[i]]+r[j+1:] for i,r in enumerate(deriv)]
                updates.append(determinant(mat,self.modulus)*inv%self.modulus)
            for j,value in zip(columns,updates):
                coords[j][degree]=value
        assert all(self.coefficient(row,coords,n)==0 for row in tables for n in range(ORDER+1))


def infinity_chart(g,high):
    ctx=g.context()
    if high:
        degree=max(sum(k[:4]) for k in g.to_dict())
        return ctx.from_dict({(k[0],k[1],k[2],degree-sum(k[:4]),0,0):c for k,c in g.to_dict().items()})
    def weight(k):return k[0]+sum(k[2:5])+4*k[5]+2*k[6]
    degree=max(map(weight,g.to_dict()))
    return ctx.from_dict({(k[0],0,degree-weight(k),k[3],k[4],k[5],k[6]):c for k,c in g.to_dict().items()})


def unit_corner(high, simple_infinity=False):
    eq,phi,f=([infinity_chart(g,True) for g in high] if simple_infinity else high)
    modulus,s,u=high_residue(eq,phi,simple_infinity)
    high_jets=Jet(modulus,s,u,ZERO)
    def high_terms(g):
        return [((k[0],k[3],k[1],k[2],0,0),c) for k,c in g.to_dict().items()]
    tables=[high_jets.table(high_terms(g)) for g in (eq,phi,f)]
    coords=[[ZERO]*(ORDER+1) for _ in range(5)]
    high_jets.solve(tables,(0,1,2),coords)
    b2=coords[2][2]
    inverse(b2,modulus)
    print("High shape is simple; coefficient of the quadratic term is",mod8101(b2),flush=True)

    # q^2 a and q x are integral over the chart with u,v units:
    # the rescaled rows R10 and R6 have unit leading x^3 and a^3.
    native,mixed=raw_low()
    def low_terms(g):return [((k[0],k[2],k[3],k[4],k[5],k[6]),c) for k,c in g.to_dict().items()]
    if simple_infinity:
        native=[infinity_chart(g,False) for g in native]
        mixed=infinity_chart(mixed,False)
        ctx=native[0].context()
        assert native[3].subs({0:0,2:0})==80*ctx.gen(5)**3
        v=((30*s+5)/8-u)%modulus
        inverse(u*v%modulus,modulus)
        r=native[0].subs({0:0,2:0,5:0})
        factors=[(g,m) for g,m in r.factor()[1] if g.degrees()[6]==1]
        assert sorted(m for _,m in factors)==[1,2]
        def evaluate(g):return high_jets.table(low_terms(g)).get((0,0,0,0,0,0),ZERO)
        def pick(m):
            g=next(g for g,n in factors if m==n)
            return (-evaluate(g.subs({6:0}))*inverse(evaluate(g.derivative(6)),modulus))%modulus
        first,second=pick(2),pick(1)
        cases=[(first,1,0,2),(second,0,3,5)]
    else:
        _,gaps=coefficients()
        v=((30*s-10)/8-u)%modulus
        def gap(g):
            return sum((c*s**e[1]*u**e[2]*v**e[3] for e,c in g.subs({0:0,4:0}).to_dict().items()),ZERO)%modulus
        first=gap(gaps[1])*inverse(u,modulus)%modulus
        second=gap(gaps[2])*inverse(v,modulus)%modulus
        cases=[(first,1,4,5),(second,0,1,2)]
    inverse(first-second,modulus)
    for x0,slot,obstruction,expected_order in cases:
        J=Jet(modulus,s,u,x0)
        work=[r[:] for r in coords]
        ltab=J.table(low_terms(mixed))
        rtab=J.table(low_terms(native[slot]))
        J.solve([ltab,rtab],(3,4),work)
        test=J.table(low_terms(native[obstruction]))
        values=[J.coefficient(test,work,n) for n in range(ORDER+1)]
        k=next(i for i,v in enumerate(values) if v)
        print("Residual slot",obstruction,"order",k,"initial",mod8101(values[k]),flush=True)
        assert k==expected_order
        inverse(values[k],modulus)
    return modulus


if __name__=="__main__":
    _,e,h,f=projections(None,element=True)
    unit_corner((e,h,f))
    unit_corner((e,h,f),True)
