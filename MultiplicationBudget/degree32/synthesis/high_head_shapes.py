"""Symbolic first odd corrections to monic remainders on the two high axes."""
from flint import fmpq_mpoly_ctx


def main():
    ring=fmpq_mpoly_ctx.get(("t","a","b","c","A","k","z"))
    t,a,b,c,A,k,z=ring.gens()
    def coeff(f,i):
        return ring.from_dict({(0,)+tuple(e[1:]):value for e,value in f.to_dict().items() if e[0]==i})
    def divrem(f,monic):
        quotient=ring.constant(0)
        j=int(monic.degrees()[0])
        while f and f.degrees()[0]>=j:
            k=int(f.degrees()[0])
            term=coeff(f,k)*t**(k-j)
            quotient+=term
            f-=term*monic
        return quotient,f

    for i in (1,2):
        if i==1:
            d=t**6+a*t*t+b*t+c
            shift=t*t
        else:
            d=t**6+a*t**3+b*t*t+c
            shift=ring.constant(1)
        Q,R=divrem(t**16,d)
        V,J=divrem(Q,d)
        Eodd= -divrem(shift*Q,d)[1]
        Jodd= -2*divrem(shift*V,d)[1]-divrem(shift*J,d)[0]
        if i==1:
            assert coeff(Eodd,4)==-3*a*a and coeff(Eodd,2)==-3*b*b-6*a*c
            assert coeff(Jodd,2)==6*a and coeff(Jodd,1)==4*b
        else:
            assert coeff(Eodd,1)==a*(a*a-4*c) and coeff(Eodd,2)==-3*b*b
            assert coeff(Eodd,3)==-6*a*b and coeff(Eodd,4)==2*c-3*a*a
            assert coeff(Jodd,4)==-2

    d=t**3+a*t+c
    Q,R=divrem(t**8,d)
    correction=divrem((3*A+2*k)*t**7-((A+k)*t*t+a*k+z)*Q,d)[1]
    assert coeff(correction,1)-A*coeff(R,2)==-(2*k-A)*a**3-3*a*a*z
    assert coeff(correction,2)==2*c*z
    assert coeff(divrem(t*Q,d)[1],2)==3*a*a
    print("Both odd-column obstructions; all universal square and quartic reductions passed.")


if __name__=="__main__":
    main()
