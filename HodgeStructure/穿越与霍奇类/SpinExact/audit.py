"""Finite elementary checks for 145, 147, 150. No geometry is automated."""
from math import comb


def check_twists():
    for d in range(2, 14):
        for q in range(1, 10):
            for a, u, t in [(2, 11, 101), (5, 13, 201), (7, 14, 311)]:
                v = (q+1)*u-a
                assert v-q*u == u-a and v-(q+1)*u == -a
                terms = [(d*(q+1), u-a), (-d*q, -a), (1,t), (-1,t+d*v)]
                assert sum(m for m,e in terms) == d
                assert sum(m*e for m,e in terms) == 0
                b = a
                w = 2*u+b
                assert b+2*u-w == 0
                assert (-t)-(-t-d*w)+2*d*(u-w)-d*(2*u-w) == 0
    print("145/147: rank and determinant checks OK")


def monomials(degree, d):
    if d == 1:
        yield (degree,)
        return
    for i in range(degree+1):
        for rest in monomials(degree-i,d-1):
            yield (i,)+rest


def check_slots():
    count = 0
    for d, bound in [(4,5), (5,3), (6,2)]:
        for l in range(1,bound+1):
            k = l*(d+1)
            assert len(list(monomials(d+1, d))) == comb(2*d, d-1)
            for deg in (2*k-1, 2*k):
                for a in monomials(deg, d):
                    assert sum(v//l for v in a) >= d+1
                    count += 1
            shifts = [(-1,k),(1,k-1),(1,1-k),(-1,-k)]
            assert all(sum(m*e**j for m,e in shifts)==0 for j in (0,1,3,5,7))
            assert -sum(m*e*e for m,e in shifts) == 2*(2*k-1)
    print("150: Chern identities and monomial divisibility OK:", count, "monomials")


if __name__ == "__main__":
    check_twists()
    check_slots()
