"""Finite tenth centre. Exact ordered-field projection, with rational test input.
The Boolean result concerns the leading system only, not liftability.
"""
from itertools import combinations
from flint import fmpq,nmod_poly
from reflection_tenth_signs import frac,Z0,det
from sympy import Matrix, Poly, QQ, symbols, oo, Rational
from reflection_tenth_signs import finite_matrix,E,O,Z0,d,f,x,t,u,c,s,r,psi,jet,P
import reflection_free_tenth_g as unit

even,mat=finite_matrix()
e0,e1,e2=even
J=e1.derivative(6)+2*f*t
base=e1.subs({6:0,8:0})
U=e0.subs({7:0,9:0})
z=symbols('z')


def bridge():
    assert E[0].subs({0:0,1:0,4:1})==2*f/3
    cols=[pp.subs({0:0,1:0,3:0,4:1}) for pp in E]
    cols[3]-=3*cols[2]
    for idx,pp in zip((1,3,4,5,6,7,8,9,10),unit.exact,strict=True):
        assert pp.compose(O,d,x,r,s,t,c,Z0)==cols[idx]
    assert e0==f*u-x*s+U
    assert e1==-f*t**2+J*t+base+2*s*c
    assert e2.derivative(8)==J-2*f*t-(4*d+2)*s
    assert e2.derivative(6).derivative(6).derivative(6)==-48
    assert J.subs({3:0})==-U.subs({3:0,5:0})
    assert base.subs({3:0,9:0}).gcd(J.subs({3:0}))==1
    mm=psi-3*jet(P[11])/2
    assert mat[0][0]*mm.derivative(1)-mat[0][1]*mm.derivative(0)==(
        -10*(30*d**2+30*d*x-6*d+10*x**2-3*x+8))
    assert mat[0][3]==0 and mat[1][3]==-x
    assert all(pp.degrees()[8]<=1 and all(mon[6]+2*mon[8]<=3 for mon in pp.monoms())
               for line in mat for pp in line)
    assert all(not pp.derivative(6) and not pp.derivative(8) for line in mat[:3] for pp in line)
    assert all(all(mon[6]+2*mon[8]<=2 for mon in pp.monoms()) for line in mat[3:6] for pp in line)
    print('All nine G^2=0 bridge equations and projection pivots checked.')


def minor(mt,inds):
    i,j,k,l=(mt[ii] for ii in inds)
    def two(u0,v0,p,q):
        return u0[p]*v0[q]-u0[q]*v0[p]
    return sum((-1)**(p+q+1)*two(i,j,p,q)*two(k,l,*(v0 for v0 in range(4) if v0 not in (p,q)))
               for p,q in combinations(range(4),2))


def singular_cases():
    # x=f=0 leaves both shifts free. Exclude by a cubic-field norm only.
    poly=J.subs({3:0})
    assert poly==2*(60*d**3-150*d**2-18*d+5)/3
    assert all((60*i**3-150*i**2-18*i+5)%7 for i in range(7))
    trip=det(*[tuple(pp.subs({3:0,5:0}) for pp in row[:3]) for row in mat[:3]])
    assert trip.degrees()[7]==2
    dd=trip.derivative(7).subs({7:0})**2-2*trip.subs({7:0})*trip.derivative(7).derivative(7)
    assert (dd%poly).degrees()[2]==2
    assert poly.resultant(dd%poly,2)==fmpq(23935192491109167783477248,2187)
    assert 23935192491109167783477248%3 and 2187==3**7
    print('Zero pivots: irreducible cubic mod 7, discriminant norm has 3-adic order -7.')
    # s nonzero. If the cubic term vanishes, the other coefficients cannot
    # all vanish. The only stripped factor is a power of f.
    pol=2*s*e2.subs({8:0})-e2.derivative(8)*e1.subs({8:0})
    assert pol.derivative(6).derivative(6).derivative(6)==-12*(f*f+8*s)
    pol=pol.compose(O,O,d,f,O,O,t,O,O,-f*f/8,O)
    q0=pol.subs({6:0})
    q1=pol.derivative(6).subs({6:0})
    q2=pol.derivative(6).derivative(6)
    assert q2.resultant(q1,2).gcd(q2.resultant(q0,2))==f**9

    # s=0, f nonzero, and a double root. All ratios lie in the original
    # odd-degree residue field. Test f before evaluating any minor.
    disc=J**2+4*f*base.subs({9:0})
    rem=frac(e2.subs({9:0,8:0}),6,J,2*f)
    value=rem.resultant(disc,2)
    div=f**9*(f-4)
    assert not value%div
    rr=value//div
    assert rr.degrees()[3]==rr.total_degree()==36
    assert all(mon[3]==sum(mon) for mon in rr.monoms())
    mod=67
    pp=nmod_poly([0]*37,mod)
    for mon,val in rr.to_dict().items():
        pp[mon[3]]=int(val.p)*pow(int(val.q),-1,mod)%mod
    assert pp.degree()==36
    assert sorted((q.degree(),j) for q,j in pp.factor()[1])==[(i,1) for i in (2,2,4,4,8,16)]
    assert rem.subs({3:4}).gcd(disc.subs({3:4}))==d-O/2
    sub={2:fmpq(1,2),3:4,9:0}
    t0=J.subs(sub)/8
    u0=-U.subs(sub)/4
    assert t0==-O/4 and u0==2*x**3-5*x**2+9*x/4-O/2
    def rep(pp):
        return pp.subs(sub).compose(O,O,d,f,O,x,t0,u0,c,s,r)
    M=[[rep(pp) for pp in line] for line in mat]
    vals=[minor(M,(0,1,2,j0)) for j0 in range(3,7)]
    gh=Z0
    for i0,j0 in [(0,1),(0,2),(1,2),(1,3)]:
        gh=gh.gcd(vals[i0].resultant(vals[j0],8))
    assert gh==1
    print('Cubic never identically zero. Double-root f factors mod 67: 2,2,4,4,8,16.')
    print('Exceptional f=4 eliminated by the four minors.')


def rat(v):
    return Rational(int(v.p),int(v.q))


def specialize(d0,f0,x0,last,*,s_if_both_zero=0):
    d0,f0,x0,last=map(fmpq,(d0,f0,x0,last))
    sub={2:d0,3:f0,5:x0}
    k0=U.subs(sub).leading_coefficient() if U.subs(sub) else fmpq(0)
    if f0:
        s0,u0=last,(x0*last-k0)/f0
    elif x0:
        s0,u0=k0/x0,last
    else:
        if k0:
            return False
        s0,u0=fmpq(s_if_both_zero),last
    sub.update({7:u0,9:s0})
    assert not e0.subs(sub)
    def ev(pp,tv=z,cv=0):
        return sum((rat(k0)*tv**mm[6]*cv**mm[8] for mm,k0 in pp.subs(sub).to_dict().items()),Rational(0))
    fixed=[0,1] if x0 else [0]
    def minors(tv,cv):
        M=Matrix([[ev(pp,tv,cv) for pp in row] for row in mat])
        for choice in combinations(range(len(fixed),8),4-len(fixed)):
            yield Poly(M[fixed+list(choice),:].det(method='berkowitz'),z,domain=QQ)

    def common(polys):
        h=Poly(0,z,domain=QQ)
        for value in polys:
            h=h.gcd(Poly(value,z,domain=QQ))
            if h.degree()==0:
                return False
        return h.is_zero or h.count_roots(-oo,oo)>0

    if s0:
        def full():
            cv=-ev(e1)/(2*rat(s0))
            yield ev(e2,z,cv)
            yield from minors(z,cv)
        return common(full())

    J0,B0=ev(J),ev(base)
    if f0 and J0**2+4*rat(f0)*B0==0:
        tv=J0/(2*rat(f0))
        if ev(e2,tv,0)!=0:
            return False
        return common(minors(tv,z))
    if not f0 and not J0:
        assert B0
        return False
    m0=Poly(ev(e1),z,domain=QQ)
    slope=Poly(J0-2*rat(f0)*z,z,domain=QQ)
    cv=(-Poly(ev(e2),z,domain=QQ)*slope.invert(m0)).rem(m0).as_expr()
    def simple():
        yield m0
        yield from minors(z,cv)
    return common(simple())


if __name__=='__main__':
    bridge()
    singular_cases()
    for point in [(0,0,0,0),(1,0,1,-2),(1,1,1,0),(1,1,1,1),(1,1,0,1),(2,4,1,-2)]:
        assert not specialize(*point)
    print('Six exact rational tests, including the leading cubic drop.')
