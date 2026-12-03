"""Initial crossing equations at the scale D8; oriented even and odd translations."""
from flint import fmpq_mpoly_ctx, fmpq
from quartic_scale_jet import div_monic_z,coeff


def crossed():
    C=fmpq_mpoly_ctx.get(('z','r','b','u','v'))
    z,r,b,u,v=C.gens();one=C.constant(1)
    d=z**3+z**2+r*z+b
    Q,rem=div_monic_z(C,z**8,d)
    B=coeff(C,rem,0,2)
    F=-z*z/6-z/3-r/2
    eq,er=div_monic_z(C,-(F+u)*Q,d)
    oq,ore=div_monic_z(C,-(F+v)*Q,d)
    _,mix=div_monic_z(C,-2*z**6/3+(5*z/18+one/6)*Q-(F+u)*oq-(F+v)*eq,d)
    rows=[coeff(C,er,0,1)-B/3,coeff(C,ore,0,1)-B/3,coeff(C,ore,0,2)]+[coeff(C,mix,0,k)-(B/18 if k==0 else 0) for k in range(3)]
    return C,rows


def main():
    R,rows=crossed();z,r,b,u,v=R.gens()
    p=rows[1].derivative(4)
    assert p==-3*r*r+6*r-4*b-1
    sub=rows[1].subs({4:0})
    def line(f,i,num,den):
        deg=int(f.degrees()[i]);return sum((R.from_dict({m[:i]+(0,)+m[i+1:]:c})*num**m[i]*den**(deg-m[i]) for m,c in f.to_dict().items()),R.constant(0))
    plane=[]
    for h in rows[2:]:
        g=line(h.compose(z,r,b,v,v),4,-sub,p)
        while not g%p:g=g//p
        plane.append(g)
    g=None
    for f in plane[1:]:
        h=plane[0].resultant(f,2)
        assert h.degrees()[1]<=16
        g=h if g is None else g.gcd(h)
    expected=r**2*(5*r*r-6*r+3)**2
    assert not g%expected and (g//expected).is_constant()
    h=p.resultant(sub,2);expected=r*(5*r*r-6*r+3)
    assert not h%expected and (h//expected).is_constant()
    at=[h.subs({1:0}) for h in plane]
    gg=at[0]
    for z0 in at[1:]:gg=gg.gcd(z0)
    assert (gg/((4*b+1)**2)).is_constant() if not gg%((4*b+1)**2) else (gg/(4*b+1)).is_constant()
    lo=[h.subs({1:0,2:fmpq(-1,4)}) for h in rows]
    assert lo[2]==7*v/2+fmpq(2,3) and lo[5]==2*u*v and lo[3]==6*u*v+2*(u+v)/3
    print("At the crossing and finite quartic radius, both incidence systems have only an even-degree quadratic guard.")


if __name__=='__main__':main()
