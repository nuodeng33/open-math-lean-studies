"""All four places of the double-contact target curve at the tenth-coefficient pole."""
from flint import fmpz_poly, fmpq_poly, nmod_poly
from fractions import Fraction as Q
from math import comb


def integer_kernel(m):
    # Four times the contact quotient for x^m at a=1.
    return fmpz_poly([4*comb(m-1-j,3)-(comb(m,3) if j==0 else 0)
                      for j in range(m-3)])


def signs_at_ends(f):
    p=fmpq_poly(f)
    row=[p,p.derivative()]
    while row[-1].degree()>0:
        row.append(-(row[-2]%row[-1]))
    def signlist(side):
        signs=[z.leading_coefficient()*side**z.degree() for z in row]
        return sum(a*b<0 for a,b in zip(signs,signs[1:]))
    return signlist(-1),signlist(1)


def irreducible_mod(f,p):
    g=nmod_poly([int(x) for x in f],p)
    assert g.degree()==f.degree()
    assert [(v.degree(),e) for v,e in g.factor()[1]]==[(f.degree(),1)]


def main():
    A,B=integer_kernel(10),integer_kernel(32)
    yplus=fmpz_poly([1,1])
    W=B.derivative()*A-A.derivative()*B
    H=W//yplus**3
    assert not W%yplus**3 and H(-1)!=0
    H=H//H.content()
    irreducible_mod(H,107)
    first=A.derivative()//A.derivative().content()
    irreducible_mod(first,11)
    assert H.gcd(A)==H.gcd(B)==fmpz_poly([1])
    assert A.gcd(first)==fmpz_poly([1])
    for f,number in ((A,0),(B,0),(first,1),(H,0)):
        left,right=signs_at_ends(f)
        assert left-right==number
    assert A(0)>0 and B(0)>0
    assert B(-1)==56*A(-1)
    K=B-56*A
    for _ in range(4):
        assert K(-1)==0
        K=K.derivative()
    assert K(-1)==4*36960
    for m in range(6,33,2):
        even=integer_kernel(m)
        assert even.derivative()(-1)==even(-1)
        assert even.derivative().derivative()(-1)==even(-1)
        assert even.derivative().derivative().derivative()(-1)==0
    V=integer_kernel(29)
    assert V.derivative()(-1)-V(-1)==14
    assert -Q(14*6,4*36960)==-Q(1,1760)
    # Leading two independent far-node equations after putting X=b.
    U,Astar=-Q(14,3),-Q(3,44)
    assert 28+6*U==0 and 1+U-1/(4*Astar)==0
    # The same simple nonic prime used in real_nonic_contact.py.
    ref=-Q(1736,9)
    for L,expect in ((-Q(56),12),(-Q(14,3),6)):
        ratio=Q(2)*ref/L
        val=ratio.numerator*pow(ratio.denominator,-1,23)%23
        assert val==expect and val**2%23!=1
    assert 7*5+22*(1+3+30)==783
    print("Four contact places: 7x5 + 22x1 + 22x3 + 22x30 = 783.")
    print("Positive contact tails: 1 at +infinity, 3 at -infinity; the real outer cubic is d^3=-Y29/1760.")


if __name__=="__main__":
    main()
