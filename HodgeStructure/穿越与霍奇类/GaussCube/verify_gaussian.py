"""Exact arithmetic checks for the Gaussian product quotient and the change of polarization.
Python 3.10+, standard library only. It does not check geometric support or [71].
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import prod


# Sparse polynomial arithmetic over Z, with alphabetic indeterminates
class Poly(dict):
    @staticmethod
    def lift(x):
        return x if isinstance(x, Poly) else Poly({"": x} if x else {})

    def __add__(a, b):
        b = Poly.lift(b)
        ret = Poly(a)
        for k, n in b.items():
            ret[k] = ret.get(k, 0) + n
            if not ret[k]:
                del ret[k]
        return ret

    __radd__ = __add__

    def __neg__(a):
        return Poly({k: -n for k, n in a.items()})

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return (-a) + b

    def __mul__(a, b):
        b = Poly.lift(b)
        ret = Poly()
        for k, n in a.items():
            for l, m in b.items():
                key = "".join(sorted(k + l))
                ret[key] = ret.get(key, 0) + m*n
                if not ret[key]:
                    del ret[key]
        return ret

    __rmul__ = __mul__

    def __pow__(a, n):
        assert n >= 0
        return prod([a]*n, start=Poly.lift(1))


def xyz(*names):
    return (Poly({k: 1}) for k in names)


def verify():
    x, y, t, P, Q, c, s, w, z = xyz(*"xytPQcswz")
    X, Y = x*t**2, y*t**3
    # Quotient equation before eliminating the scaling parameter t
    assert Y**2-X**3-P*Q*s**3*(s-1)**3*X == (
        t**6*(y**2-x**3-x) + X*(t**4-P*Q*s**3*(s-1)**3)
    )
    X = c*P*s**2*(s-1)
    Y = X*w
    delta = c*w**2 - s*(s-1)*(c**2*P*s + Q*(s-1))
    assert Y**2-X**3-P*Q*s**3*(s-1)**3*X == X*P*s**2*(s-1)*delta
    a, b, u, v, m, n, r, g, k = xyz(*"abuvmnrkg")
    # P=(s-1)abuv, Q=s mnrg, w=s(s-1)k
    assert (
        c*(s*(s-1)*k)**2-s*(s-1)*(c**2*(s-1)*a*b*u*v*s+s*m*n*r*g*(s-1))
        == s**2*(s-1)**2*(c*k**2-c**2*a*b*u*v-m*n*r*g)
    )
    # Unit changes in the graph chart for known fourfold
    e, X, L, B, C = xyz(*"eXLBC")
    assert (c*(e*z)**2-e**3*L*s**2-e**2*B*s-e*C == e*(c*e*z**2-L*(e*s)**2-B*(e*s)-C))
    # Diagonal group invariant tensor multiplicities over Q(i)
    counts = Counter()
    for j in (1, 3):  # E character
        for j1, j2, j3, jp in product(range(4), repeat=4):
            if not all((l+j) % 4 == 0 for l in (j1, j2, j3, jp)):
                continue
            curve_holo = 1 if j1 == 3 else 5
            for I in combinations(range(6), 3):
                h = sum(i < curve_holo for i in I) + (j==1) + (jp==3)
                counts[j, h, 5-h] += 1
    assert counts == Counter({(j, h, 5-h): 10 for j in [1, 3] for h in [2, 3]})
    print("PASS quotient, fixed pencil, graph equations and four multiplicities 10")
    # Hermite trace determinant. Test the sign matching for all patterns at m=6.
    for d, r in ((2, 3), (6, 1)):
        assert d*r == 6
        derivative = tuple((-1)**(d-j-1) for j in range(d))
        checked = 0
        for sgn in product((-1, 1), repeat=d):
            if prod(sgn) != -1:
                continue
            bad = [j for j in range(d) if sgn[j] != derivative[j]]
            assert len(bad) % 2 == 0
            signs = [1]*d
            for i, j in zip(bad[::2], bad[1::2]):
                signs[i] *= -1
                signs[j] *= -1
            assert prod(signs) == 1
            assert all(i*j*k > 0 for i, j, k in zip(sgn, derivative, signs))
            assert (d*(d-1)//2) % 2 == 1 and (1-r) % 2 == 0
            checked += 1
        assert checked == 2**(d-1)
        print("PASS d,r =", (d,r), "sign masks", checked)
    def det(M):
        return sum((-1)**sum(x>y for x,y in combinations(J,2))*prod(M[k][j] for k,j in enumerate(J))
                   for J in permutations(range(len(M))))
    # First-jet calculation in [71] section 4
    # coefficients A0,A1,A2,B0,B1,B2,C0,C1,D0,D1
    rho, = xyz("p")
    def rows(h, T, f):
        return [[1,h,h*h,T,T*h,T*h*h,0,0,f,f*h],
                [0,1,2*h,0,T,2*T*h,0,0,0,f],
                [0,0,0,1,h,h*h,0,0,0,0],
                [0,0,0,0,0,0,1,h,0,0],
                [0,0,0,0,0,0,0,0,1,h]]
    A = rows(0,0,0)+rows(rho,1,-1)
    assert det([row[2:3]+row[4:6]+row[7:8]+row[9:] for row in A[5:]]) in (rho**6,-rho**6)
    B = [row[2:3]+row[4:6]+row[7:8]+row[9:] for row in A[5:]]
    # First five rows use zero-based columns (0,1,3,6,8), with shuffle sign.
    sign = (-1)**sum(j-i for i,j in enumerate((0,1,3,6,8)))
    assert sign*det(B) == -rho**6
    print("PASS [71] first jet determinant -rho^6")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    verify()
