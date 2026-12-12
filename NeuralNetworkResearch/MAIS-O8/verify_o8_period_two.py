"""Check the exact sector and derivative computations in PERIOD-TWO-EXCLUSION.md."""
from fractions import Fraction as Q
import sympy as sp
from verify_o8_bounded_offsets import data, sectors, intersect, multitied, dot


def single_ties(L):
    D = data(L)
    X = [x for x, y in D]
    count = 0
    for i, (x, _) in enumerate(D):
        for J in sectors(X, i):
            if not J:
                continue
            count += 1
            constraints = []
            for k in [1, 2]:
                # L^2 times the scaled weights are L(1-e)+e on top, e elsewhere.
                values = [D[j][1]*(X[j][k]-x[k]) for j in J]
                start = L*sum(c for c, j in zip(values, J) if X[j][2] == L)
                slope = sum(values)-start
                constraints.extend([(Q(start), Q(slope), False),
                                    (Q(-start), Q(-slope), False)])
            assert intersect(constraints) is None, (L, i, J)
    return count


def check_four():
    _, _, roots, persistent = multitied(4)
    assert persistent == [(16, -1, -4)]
    assert sorted(e for e in roots if e < Q(4, 7)) == [
        Q(4, 27), Q(2, 11), Q(6, 29), Q(8, 35), Q(16, 45),
        Q(4, 11), Q(12, 29), Q(24, 53), Q(9, 19), Q(6, 11)]
    u = persistent[0]
    P, Z = (1, 0, 4), (1, 4, 3)
    active = [(x, y) for x, y in data(4) if dot(x, u) > 0]
    assert all(x[2] < 4 for x, y in active)
    h = tuple(sum(x[k]*y for x, y in active) for k in range(3))
    assert h == (1, -12, 7)
    assert (dot(h, P), dot(h, Z), dot(P, P), dot(P, Z), dot(Z, Z)) == (29, -26, 17, 13, 26)


def check_product():
    r, eta, a, b, c = sp.symbols("r eta a b c")
    def jac(s, t):
        return sp.Matrix([[-r, eta*s, eta*t], [eta*s, 1, 0], [eta*t, 0, 1]])
    # Orthonormal coordinates with h0=(a,0) and h1=(b,c).
    assert sp.expand((jac(b, c)*jac(a, 0)-sp.eye(3)).det()) == eta**4*a**2*c**2


if __name__ == "__main__":
    check_four()
    check_product()
    print("L=4 nonempty single-tie sectors checked:", single_ties(4))
    print("persistent ray, exception list and symbolic two-step determinant: PASS")
