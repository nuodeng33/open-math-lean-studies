"""Universal rank of the constant-octic column over every formally real field."""
from flint import fmpq
from even_axis_native import build


def main():
    ring,rows=build(None)
    v,c,b,a,t,e,l2,l1,l0,s,k,z=ring.gens()
    x=list(ring.gens())
    x[11]=rows[6].subs({11:0})
    x[7]=rows[7].compose(*x).subs({7:0})/2
    assert not rows[6].compose(*x)
    # z contains l2 but not l1, so this ordered substitution works simultaneously.
    assert not rows[7].compose(*x)
    last=[f.compose(*x) for f in rows[8:]]
    column=[f.derivative(10) for f in last]
    assert column[0]==-(24*b-24*a-1)/8 and not column[1]
    assert column[2]==3*(8*a*e+32*a+e-32*l2-12)/32
    assert column[3]==-(6*b*e-72*b+12*a*e+144*a-3*e-72*l2+240*s-104)/16

    x=list(ring.gens())
    x[2]=a+fmpq(1,24)
    x[6]=(8*a*e+32*a+e-12)/32
    x[9]=e/48+fmpq(1,3)
    assert not any(f.compose(*x) for f in column)
    q=1152*last[1].compose(*x)
    assert q==11520*a*a+240*a*e-4800*a+5*e*e-182*e+2216
    assert 20*q==25*(96*a+e-20)**2+3*(5*e-88)**2+11088
    print("Both high pivots are units. On the simultaneous zero set of all constant-column slopes, the remaining primitive row times 23040 is a positive sum of squares.")


if __name__=="__main__":
    main()
