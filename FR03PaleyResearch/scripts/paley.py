"""Core utilities for FR-03 numerics (evidence only, not proofs)."""
import numpy as np

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True

def primes_1mod4_near(targets):
    out = []
    for t in targets:
        n = int(t)
        while not (n % 4 == 1 and is_prime(n)): n += 1
        out.append(n)
    return out

def legendre_table(p):
    chi = -np.ones(p, dtype=np.int8)
    chi[0] = 0
    sq = (np.arange(1, p, dtype=np.int64) ** 2) % p
    chi[sq] = 1
    return chi

def chi_matrix(chi, S):
    S = np.asarray(S, dtype=np.int64)
    p = len(chi)
    return chi[(S[:, None] - S[None, :]) % p].astype(np.float64)

def paley_frame(p):
    """Explicit Phi_p (N x (p+1)); column p is the infinity column."""
    chi = legendre_table(p)
    Q = np.array(sorted(set(((np.arange(1, p) ** 2) % p).tolist())))
    N = (p + 1) // 2
    Phi = np.zeros((N, p + 1), dtype=complex)
    Phi[0, :p] = p ** -0.5
    j = np.arange(p)
    Phi[1:, :p] = np.sqrt(2.0 / p) * np.exp(-2j * np.pi * np.outer(Q, j) / p)
    Phi[0, p] = 1.0
    return Phi, Q

def gram_eigs(chi, S, with_inf=False):
    """Eigenvalues of Gram of (Phi_p)_S using the exact formula
    G = I + p^{-1/2} chi(x-y) (finite), <phi_inf, phi_x> = p^{-1/2}."""
    p = len(chi)
    k = len(S)
    G = np.eye(k) + chi_matrix(chi, S) / np.sqrt(p)
    if with_inf:
        G2 = np.eye(k + 1)
        G2[:k, :k] = G
        G2[k, :k] = G2[:k, k] = p ** -0.5
        G = G2
    return np.linalg.eigvalsh(G)

def kappa(chi, S, with_inf=False):
    w = gram_eigs(chi, S, with_inf)
    return np.sqrt(w[-1] / w[0]) if w[0] > 0 else np.inf

def lam_extremes(chi, S):
    w = np.linalg.eigvalsh(chi_matrix(chi, S))
    return w[0], w[-1]
