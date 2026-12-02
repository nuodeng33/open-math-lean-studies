"""Check the three prefix quadrics, intersection fields and the order-two filter."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def high(A,B,k,l,chi):
    d10,d9=A+k,B+l
    d7=chi+A*l+B*k
    m18,m17=A+d10,B+d9
    m15=chi+d7+A*d9+B*d10
    p30,p29=A+2*d10,B+2*d9
    p27=chi+2*d7+2*A*d9+2*B*d10+2*d10*d9
    assert m15==2*d7+2*A*B
    assert 6*chi==2*p27+15*A*B-3*A*p29-3*B*p30-p30*p29
    assert 6*d7==2*p27-p30*p29-3*A*B
    assert 3*m15==2*p27-p30*p29+3*A*B


def check_curves():
    # Interpolating the identities is unnecessary for the proof. This tests
    # both the ordinary specialization and independent parameter symbols
    # via enough integer values for the degree-two discriminants.
    for g in map(Q,[0,2,3,5]):
        sums=[2*(g-1),4*(1-g)/3]
        prod=[(g-1)/3,(1-g)/3]
        assert sums[0]**2-4*prod[0]==4*(g-1)*(g-Q(4,3))
        assert sums[1]**2-4*prod[1]==4*(1-g)*(1-4*g)/9
        # At each infinite D/M point the local equations are
        # (g-1)*x - 3*y and (g-1)*x + 3*y.
        assert 6*(g-1)!=0


def first_jet_degrees():
    valid=[]
    for i,j,k,l in product(range(7),range(7),range(13),range(21)):
        if i+j>6 or k<=i or l<=j or k+l!=27:
            continue
        # D-its truncation is still in U and P-its truncation is still in
        # Z when that truncation belongs to the fixed span of 1,x.
        if (i<=1 and k>10) or (j<=1 and l>18):
            continue
        # Three possible comparisons of the first high-tail orders.
        if min(k+j,i+l)<=8 or k+j==i+l:
            valid.append((i,j,k,l))
    assert not valid


if __name__=="__main__":
    for args in product(range(-2,3),repeat=5):
        high(*args)
    check_curves()
    first_jet_degrees()
    for j in (4,5,6):
        parts=[comb(j,i)*comb(32-j,12-i) for i in range(j+1)]
        assert sum(parts)==comb(32,12)
        assert {i for i,x in enumerate(parts) if x%2}=={4,j-4}
    print("Three head equations; two quadratic fields; no possible first-product 27th pivot.")
    print("Universal low multiplication: only ordered splits {4,j-4} have odd weight.")
