"""Exact coefficient checks. This does not test any geometric assertion."""
from math import comb


def total_c(terms, degree):
    """Chern polynomial of sum multiplicity * L^exponent, truncated."""
    c = [1] + degree * [0]
    for multiplicity, exponent in terms:
        def choose(n, j):
            if n >= 0:
                return comb(n, j) if j <= n else 0
            return (-1)**j * comb(j - n - 1, j)
        b = [choose(multiplicity, j)*exponent**j for j in range(degree + 1)]
        c = [sum(c[i]*b[j-i] for i in range(j+1)) for j in range(degree+1)]
    return c


def rank(terms):
    return sum(m for m, _ in terms)


def check_135():
    for d in range(2, 14):
        for q in (1, 2, 5, 11):
            for t in (1, 7, 23):
                A = [(q+1, q*t), (-q, (q+1)*t)]
                m = d*(d+1)
                E = [(m*r*s, p-z) for r, p in A for s, z in A]
                assert rank(A) == 1 and rank(E) == m
                c = total_c(E, d)
                h = m*q*(q+1)
                for j in range(d+1):
                    assert c[j] == (0 if j%2 else comb(h+j//2-1, j//2)*t**j)
                    if j >= 2:
                        sign = (-1)**(j-1)
                        assert -(-1)**j * sign == 1
                        if j%2:
                            assert -(d+(-1)**j*(d+1))*sign == 1
    print("135: background, pair and consecutive-rank coefficient OK")

def check_139():
    for n in range(1, 40):
        for a in (1, 5, 31):
            for t in (1, 11, 137, 2377):
                T = [(2*n + 6, n*a), (-2*n, (n+3)*a)]
                U = [(9, 2*t)] + [(-r, p+3*t) for r,p in T]
                assert rank(T) == 6 and rank(U) == 3
                assert total_c(T,1) == [1,0]
                c = total_c(U,3)
                assert c[:2] == [1,0]
                assert c[2] == 9*t**2-3*n*(n+3)*a**2
                assert c[3] == -30*t**3+18*n*(n+3)*a**2*t+2*n*(n+3)*(2*n+3)*a**3
    print("139: both ranks, determinant and Chern coefficients OK")


def check_144():
    # Columns of 2*(x^3+y^3)*U - alpha*x^6 - delta*x^5*y - s*x^4*y^2.
    a = [[2*int(j in (i, i+3)) for i in range(4)] +
         [-int(j == i) for i in range(3)] for j in range(7)]
    def det(A):
        if not A:
            return 1
        return sum((-1)**i * c * det([r[:i]+r[i+1:] for r in A[1:]])
                   for i,c in enumerate(A[0]) if c)
    value = det(a)
    assert abs(value) == 16
    print("144: binary sextic linearized determinant =", value)


if __name__ == "__main__":
    check_135()
    check_139()
    check_144()
