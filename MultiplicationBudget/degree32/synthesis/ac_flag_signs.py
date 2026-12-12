"""The two-parameter A/C sign flag. Exact rational and prime field tests.

Run in the synthesis directory. Reuses all three joint charts and the
unnormalized sextic in the bounded-flag calculation.
"""
import sympy as sy
import a_finite_flag as af
from ac_transverse_signs import joint,Q,src,aval,Y,red,reduced,sub,lift
from c_wall_duals import normal,WITNESS,boundary,third_wall


def offset(j,h):
    # Change in the C^2 coefficient, keeping the other 28 labels fixed.
    ev=third_wall if j==4 else lambda c:boundary(c,j)
    def f(x,y):
        c=list(map(Q,WITNESS))
        c[21]+=x
        c[3 if j==4 else 19]+=y
        return lift(ev(c),h)[0]
    a,b=f(0,0)
    c,d=sub(f(1,0),(a,b))
    e,g=sub(f(0,1),(a,b))
    assert red(c*g-d*e)
    return (b*e-a*g)/(c*g-d*e)


def sextic(P):
    S=list(reversed(src.ssqrt(src.reverse_series(P,32,17))[:17]))
    p,q=S[14],S[13]
    H=p*q-4*S[11]/3
    x=af.x
    form=sy.cancel(af.B.subs(af.y,af.H/(16*x))*x**3)
    assert q and H
    poly=sy.Poly(form.subs({af.H:H,af.p:p,af.q:q,**dict(zip(af.V,S))}),x)
    return poly.clear_denoms(convert=True)[1].primitive()[1]


def test_prime(f,p):
    # Frobenius: all factor degrees divide 6, none divide 2 or 3.
    x=sy.Poly(af.x,af.x,modulus=p)
    h=sy.Poly(f,af.x,modulus=p).monic()
    assert h.degree()==6
    def power(z):
        a=x**0
        j=p
        while j:
            if j%2:
                a=(a*z)%h
            z=(z*z)%h
            j//=2
        return a
    z=x
    for j in range(1,7):
        z=power(z)
        if j in (2,3):
            assert (z-x).gcd(h).degree()==0
    assert z==x


def chart(j):
    aa,cc,P=joint(j,Q(3))
    mat=[list(map(red,aval(Y.derivative(jj),aa)[:31])) for jj in range(2,32)]
    rows,pivots=reduced(mat,31)
    k,=set(range(31))-set(pivots)
    lam=-rows[pivots.index(11)][k]%101
    mu=normal(j,cc)[3]
    a0=offset(j,Q(3))
    assert cc[21]==WITNESS[21]+a0
    dx=red((offset(j,Q(104))-a0)/101)
    assert (dx,mu,lam)=={1:(81,35,93),2:(35,41,60),4:(6,2,37)}[j]
    f=sextic(P)
    expected=[-32,192,-112,96,234,0,-27] if j==4 else [-32,576,-448,48,702,0,-729]
    assert f.all_coeffs()==expected
    p=29 if j==4 else 5
    test_prime(f,p)
    print(f'C wall {j}: dx, mu3, lambda11 = {dx}, {mu}, {lam}; irreducible mod {p}.')


def supports():
    # Y3 = R3 + [X^3]S^2. The high arguments below must not need R3.
    from a_shift_zero import face,ee
    from a_linear_endpoint import endpoint
    for pp in ee:
        _,head=face(pp,(1,0,1,1,1))
        assert not head.derivative(22)
    # endpoint() checks the four triangular pivots internally.
    for pp in endpoint():
        assert not pp.derivative(22)
    print("No R3 in the triangular finite axis or the linear endpoint.")


if __name__=='__main__':
    for j in (1,2,4):
        chart(j)
    supports()
