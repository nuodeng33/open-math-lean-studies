"""Uniform Newton support bounds for the strong linear slot (no target sampling)."""
from itertools import product


def exponent_bounds(row, constant_shift, i, j, k):
    # i,j,k count u,y,z in the explicit at-most-quadratic part. The cubic
    # part in the sixth slot is dealt with separately in the proof.
    n=32-row-12*constant_shift-8*i-10*j-11*k
    for a,l,b in product(range(9), repeat=3):
        # a copies of Q, l strong odd head slots, b bounded physical odd slots.
        if 4*a+7*l+3*b>n or (l+b+k)%2!=row%2:
            continue
        # Report twice the Q-weight at m=1, and the Q-weight at m=Q.
        yield 2*a+3*(l-row%2)+4*j+5*k, a+2*(l-row%2)+3*j+3*k


def main():
    for i,j,k in product(range(3),repeat=3):
        if i+j+k<=2:
            for first,last in exponent_bounds(6,0,i,j,k):
                assert first<=2*(6-2*i) and last<=9-3*i
            for first,last in exponent_bounds(9,0,i,j,k):
                assert first<=2*(4-2*i) and last<=4-2*i
        if i==0 and j+k<=1:
            for first,last in exponent_bounds(6,1,i,j,k):
                assert first<=6 and last<=4

    # In E_11 / delta^3 (the physical odd polynomial), isolate the three
    # strong inputs and bound every remaining term when Q^(3/2)<<delta<<Q^2.
    for a,l,b in product(range(9),repeat=3):
        if 4*a+7*l+3*b>21 or (l+b)%2!=1 or (a,l,b)==(0,3,0):
            continue
        assert l<3
        assert 2*a<=3*(3-l)
    # The first remaining q coefficient of the fourth-shift slope and of
    # J9 comes solely from the strong slot times integral even data.
    for n in (11,13):
        for a,l,b in product(range(9),repeat=3):
            if 4*a+7*l+3*b>n or (l+b)%2!=1:continue
            if l==1 and b==0 and a==1:continue
            assert l<=1
            assert 2*a+3*(l-1)<2 or (l==1 and b>0 and a<=1)
    print("Both endpoint weights bound all quadratic shift coefficients; only the three strong slots reach E11/delta^3.")


if __name__=="__main__":
    main()
