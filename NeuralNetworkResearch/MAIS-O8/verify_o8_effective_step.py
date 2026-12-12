"""Exact sufficient dyadic step tests for the one-live reversal proofs.

This is a check of constants, not simulation or proof of a selection law.
"""
from fractions import Fraction as Q
from math import ceil


def up_power(q):
    """An integer power of two strictly above positive q, at least two."""
    q = Q(q)
    return 1 << max(1, q.numerator.bit_length()-q.denominator.bit_length()+1)


def certificate(L, epsilon):
    epsilon = Q(epsilon)
    if not isinstance(L, int) or L < 4 or not 0 < epsilon <= 1:
        raise ValueError("require an integer length L >= 4 and 0 < epsilon <= 1")
    B, N = 2*L+1, L*L
    weight = epsilon/N
    ell, r_lo = weight/2, weight/4  # e < 3
    geom = 6*B**2
    C = sum((4*B**2)**j for j in range(1, N+2))
    delta = Q(1, 48*C)
    U = 1+2*B**2*C
    b = rho = delta/(4*U)
    c = ell*rho/2
    # log_e(2C/ell) < log_2(2C/ell) < exponent below.
    exponent = up_power(2*C/ell).bit_length()-1
    M2 = up_power(max(2*exponent/b, 4/(ell*rho)))
    assert b*M2/2 >= exponent and 2/(ell*M2) <= rho/2
    p0 = Q(1, 16*B)
    mu = min(ell*p0/(256*M2), r_lo/256)
    gamma = mu*p0/(2*M2)
    J0 = 2*B**2+1
    K = up_power(8*J0/gamma)
    nu = gamma/(32*B)
    assert Q(J0, K) < gamma/8 and 4*mu**2/ell <= gamma/32
    assert Q(1, 3)-2*nu-B*p0 >= Q(1, 4)
    assert min(r_lo/16, mu*p0/M2)-3*B*nu >= 3*gamma/2
    alpha = min(Q(1, 4), nu/(geom*B**2))
    slope = gamma/(2*N)
    err = 0
    for j in range(1, N+1):
        D = max(4/alpha, 2*err/(alpha*slope))
        err = (B**2+3*gamma/2-j*slope)*D
    T = max(1, ceil(4*err/gamma))
    Lambda = J0+K*B**2+4*K*K*mu**2/ell
    C2 = 2*B**2+K*B**2+4*K*K*mu**2/ell
    d = weight/4
    kappa = d**2/(64*B)
    assert (d-2*kappa)*(d-2*kappa-d/8)-2*B*kappa >= d*d/2
    alpha = min(Q(1, 4), kappa/(geom*B**2))
    drift, loss = d*d/2, 0
    for _ in range(N):
        D = max(4/alpha, 4*loss/(alpha*drift))
        drift /= 2
        loss = (B**2+drift)*D

    def passes(power):
        # eta = 2^(-2*power). Use log(2) < 1 in (22).
        root = Q(1, 1 << power)
        eta = root**2
        if eta > min(1, rho/(2*B**2), delta/(4*U*(1+B**2)), Q(1, 512*B**3)):
            return False
        if K*root > Q(1, 4) or 8*K*K*B*B*eta > 1:
            return False
        if K*root*M2/2 > 1:
            return False
        cost = B**2*eta/c + eta**2*B**2 + K*eta*(Q(1, M2)+mu)
        if cost + K*root/2 + C2*eta**2*T > Q(1, 8):
            return False
        tol = 4*Lambda*(T+1)*(eta/(K*mu)+eta**2)
        if tol >= Q(1, 4) or B*(3*tol+B**2*eta*M2*(T+1)/4) > nu:
            return False
        return (eta**2*B**2 < Q(1, 2) and loss*eta**2 < Q(1, 4)
                and loss**2*eta**4+2*loss**2*eta**2/drift+2*loss*eta**2 < 1)

    power = 1
    while not passes(power):
        power *= 2
    return 2*power


if __name__ == "__main__":
    for eps in (Q(1, 50), Q(1, 5), Q(1)):
        exponent = certificate(4, eps)
        print(f"L=4 epsilon={eps} sufficient positive steps <= 2^(-{exponent})")
