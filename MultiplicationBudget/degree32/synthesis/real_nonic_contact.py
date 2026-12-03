"""Local splitting of the nonic real pole after marking a fivefold contact."""
from fractions import Fraction as Q
from flint import nmod_poly
from quartic_nonic_lift import residue, sample


def main():
    n, invariant, vector, rho, eta = data = residue()
    # phi_m = m(m-1)(m-2)(4-m) X^(m-3).
    phi = lambda m: m*(m-1)*(m-2)*(4-m)
    top = -Q(phi(32), phi(10))
    assert top == -Q(1736, 9)
    p,r,point = sample(data)
    S, alpha = point[2],point[7]
    leading = -alpha*pow(S,6,p)*(3*r*r+6*r-7)*pow(16,-1,p)%p
    assert (p,r,leading) == (1013,571,226)

    def reduction(f):
        return nmod_poly([int(a.p)*pow(int(a.q),-1,23)%23 for a in f],23)

    N,I=reduction(n),reduction(invariant)
    r=15
    assert N(r)==0 and N.derivative()(r)==19 and I(r)==8
    val=9*int(I(r))**6*(3*r*r+6*r-7)*pow(1736*16*32**6,-1,23)%23
    assert val==2 and pow(val,2,23)==4
    binomial=nmod_poly([-val]+[0]*10+[1],23)
    assert [(z.degree(), e) for z,e in binomial.factor()[1]]==[(11,1)]
    print("Nonic pole Y10 leading coefficient: 226 modulo 1013 at r=571.")
    print("Large contact: residue class 2 modulo 23 at the simple nonic root 15, irreducible degree 11.")
    print("Relative to the marked line, at 0: (e,f)=(11,9); at infinity: (e,f)=(1,99).")


if __name__=="__main__":
    main()
