"""Exact identities and data checks for LENGTH-FOUR-NEAR-CRITICAL.md."""
from fractions import Fraction as Q
import sympy as sp
from verify_o8_bounded_offsets import data, dot, multitied, param_single, sectors
from verify_o8_effective_step import certificate
from verify_o8_period_two import single_ties, check_product, check_four


def pair_algebra():
    A, x, k, c, tau, eta, z, gamma = sp.symbols("A x k c tau eta z gamma")
    C = A*(1-x)
    Ap = (1-k)*C + (x-k)*A + c*A
    lam = c-2*k
    assert sp.expand(Ap-((1+lam)*A+k*x*A)) == 0
    dp = k*Ap + (x-k)*A + c*x*A
    assert sp.expand(dp-x*Ap-k*((2+k)*x-x*x+lam)*A) == 0
    kick = ((k-x)*eta*tau*z - eta**2*tau*gamma*C).subs(z, eta*gamma*A)
    assert sp.expand(kick+(1-k)*eta**2*tau*gamma*A) == 0


def slope_test(e):
    D = data(4)
    X = [x for x, _ in D]
    W = [e/16+Q(x[2] == 4, 4)*(1-e) for x in X]
    gaps = []
    for i, (x, y) in enumerate(D):
        for J in sectors(X, i):
            if not J:
                continue
            s0 = sum(y*D[j][1]*dot(x, X[j])*W[j] for j in J)
            s1 = s0 + W[i]*dot(x, x)
            if s0*s1 > 0:
                gaps.append(1-min(abs(s0), abs(s1))/max(abs(s0), abs(s1)))
    n = certificate(4, e)
    assert 4*9*Q(1, 2**n) < min(gaps)/4
    print("epsilon", e, "same-sign sector tests", len(gaps), "minimum gap", min(gaps),
          "full sufficient step 2^(-%d)" % n)


def endpoint_data():
    check_four()
    assert len([e for e in multitied(4)[2] if e < Q(28, 55)]) == 9
    rows, degen = param_single(4)
    early = [row for row in rows if row[-1][0] < Q(28, 55)]
    assert not degen and len(early) == 1
    X, sign, r, t, interval = early[0]
    assert X == (1, 0, 3) and sign == -1 and interval == (0, 1, False, True)
    assert 11*r[0] == 3*t[0] == 0 and 11*r[1] == 3*t[1] < 0
    u = (33, -3, -11)
    J = [(x, y) for x, y in data(4) if dot(u, x) > 0]
    assert all(x[2] < 4 for x, _ in J)
    k0 = tuple(sum(y*x[j] for x, y in J) for j in range(3))
    k1 = tuple(a+b for a, b in zip(k0, X))
    assert (dot(k0, k0), dot(k1, k1), dot(k0, k1)) == (122, 130, 121)
    ell = tuple(a-Q(dot(k0, k0), dot(X, k0))*b for a, b in zip(k0, X))
    assert ell == (121, -11, 366) and dot(ell, k1) > 0
    assert all(dot(ell, x) > 0 for x, _ in data(4))
    P, Z = (1, 0, 4), (1, 4, 3)
    for z, b in [(0, Q(29, 26)), (1, Q(16, 52))]:
        v = tuple(a+b*c for a, c in zip(P, Z))
        g = tuple(4*a-(3+z)*c for a, c in zip(P, Z))
        assert dot(v, g) == 0 and dot(v, P) > 0
        assert all(dot(v, x) > 0 for x, _ in data(4))
    assert single_ties(4) == 309


if __name__ == "__main__":
    endpoint_data()
    pair_algebra()
    check_product()
    for eps in (Q(1, 50), Q(1, 5), Q(1, 2)):
        slope_test(eps)
    print("length-four near-critical finite checks passed")
