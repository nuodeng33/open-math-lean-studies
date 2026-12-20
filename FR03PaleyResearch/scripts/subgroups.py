"""Exact spectra of A_H for multiplicative subgroups H (and their cosets) via FFT.
rho(H) = max |eig(A_H)| / sqrt(p); cosets aH have the same |spectrum| (A_{aH} = chi(a) A_H).
Evidence only.  Usage: python3 subgroups.py PMAX AMIN AMAX out.json
"""
import numpy as np, sys, json
from multiprocessing import Pool
from paley import legendre_table, is_prime
from search import prime_factors

def prim_root(p):
    fs = prime_factors(p - 1)
    return next(a for a in range(2, p) if all(pow(a, (p - 1) // q, p) != 1 for q in fs))

def subgroup_spectrum_absmax(p, chi, g, d):
    m = (p - 1) // d
    h = pow(g, m, p)
    pw = np.empty(d, dtype=np.int64); x = 1
    for i in range(d):
        pw[i] = x; x = x * h % p
    c = chi[(1 - pw) % p].astype(float)        # c(k) = chi(1 - h^k)
    chat = np.fft.fft(c)
    if m % 2 == 0:                               # H inside Q: A_H circulant, eigenvalues chat
        return np.max(np.abs(chat.real)), np.max(chat.real), np.min(chat.real)
    # chi(h) = -1: A = D C, D = diag((-1)^i); eigenvalues +-sqrt(chat(w) chat(w+d/2))
    prod = chat * np.roll(chat, -d // 2)
    lam = np.sqrt(np.abs(prod))
    return np.max(lam), np.max(lam), -np.max(lam)

def work(p):
    chi = legendre_table(p); g = prim_root(p); out = []
    divs = [1]
    n = p - 1
    for q in prime_factors(n):
        e = 0
        while n % q == 0: n //= q; e += 1
        divs = [x * q**k for x in divs for k in range(e + 1)]
    for d in sorted(divs):
        if d < 2: continue
        a = np.log(d) / np.log(p)
        if a < AMIN or a > AMAX: continue
        am, mx, mn = subgroup_spectrum_absmax(p, chi, g, d)
        out.append((p, d, float(a), float(am / np.sqrt(p)), float(mx / np.sqrt(p)), float(mn / np.sqrt(p))))
    return out

if __name__ == "__main__":
    PMAX = int(sys.argv[1]); AMIN = float(sys.argv[2]); AMAX = float(sys.argv[3])
    ps = [p for p in range(13, PMAX, 4) if is_prime(p)]
    with Pool(8) as pool:
        res = pool.map(work, ps, chunksize=16)
    flat = [r for rr in res for r in rr]
    json.dump(flat, open(sys.argv[4], "w"))
    print(len(ps), "primes", len(flat), "subgroups")
