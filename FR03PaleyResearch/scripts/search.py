"""Adversarial search for badly conditioned Paley-frame column subsets.
Evidence only.  For each prime p = 1 mod 4 and size k, report
   rho_max(S) = lambda_max(A_S)/sqrt(p),  A_S = (chi(x-y))_{x,y in S}.
sigma_min^2 of the n*S-dilate equals 1 - rho_max(S) (n a non-residue), so
kappa((Phi_p)_{nS})^2 <= 2/(1-rho_max(S)) and >= (1+rho)/(1-rho) type bounds.
A counterexample to FR-03 needs rho_max -> 1 along k <= c p^{1/2+eps}.
"""
import numpy as np, json, sys, time
from multiprocessing import Pool
from paley import *

def top_eig(M):
    w, V = np.linalg.eigh(M)
    return w[-1], V[:, -1]

def local_search(chi, S, iters, rng, cand_pool=400):
    p = len(chi); S = list(S); inS = np.zeros(p, bool); inS[S] = True
    M = chi_matrix(chi, S); lam, v = top_eig(M)
    for it in range(iters):
        # candidate additions scored by |<chi(x - S), v>|, removal by smallest |v_i|
        cand = np.flatnonzero(~inS)
        if len(cand) > cand_pool * 5:
            cand = rng.choice(cand, cand_pool * 5, replace=False)
        rows = chi[(cand[:, None] - np.array(S)[None, :]) % p].astype(float)
        sc = np.abs(rows @ v)
        order = np.argsort(-sc)[:5]
        improved = False
        for ci in order:
            x = cand[ci]
            rem_order = np.argsort(np.abs(v))[:3]
            for ri in rem_order:
                T = S.copy(); T[ri] = x
                lam2, v2 = top_eig(chi_matrix(chi, T))
                if lam2 > lam + 1e-9:
                    inS[S[ri]] = False; inS[x] = True
                    S, lam, v = T, lam2, v2; improved = True; break
            if improved: break
        if not improved: break
    return S, lam

def alt_proj(chi, k, rng, iters=200):
    """Sparse vectors nearly in the +sqrt(p) eigenspace of A (Fourier support on Q):
    alternate projection onto Q-spectrum and k-sparse vectors."""
    p = len(chi)
    Qmask = (chi == 1)  # frequencies t with chi(t)=1 give eigenvalue +sqrt(p) (since Gauss sum = +sqrt p)
    f = rng.standard_normal(p)
    best = (-1, None)
    for it in range(iters):
        F = np.fft.fft(f); F[~Qmask] = 0; g = np.fft.ifft(F).real
        idx = np.argpartition(-np.abs(g), k)[:k]
        f = np.zeros(p); f[idx] = g[idx]
        if it % 20 == 19 or it == iters - 1:
            lam, _ = top_eig(chi_matrix(chi, idx))
            if lam > best[0]: best = (lam, np.sort(idx))
    return best

def subgroup_cands(p, k):
    # multiplicative subgroups of order d | p-1 with d in [k/2, 2k]
    g = next(a for a in range(2, p) if all(pow(a, (p - 1) // q, p) != 1 for q in prime_factors(p - 1)))
    out = []
    for d in divisors(p - 1):
        if k / 2 <= d <= 2 * k:
            h = pow(g, (p - 1) // d, p)
            H = [pow(h, i, p) for i in range(d)]
            out.append((d, H))
    return out

def prime_factors(n):
    f = []; q = 2
    while q * q <= n:
        while n % q == 0:
            if q not in f: f.append(q)
            n //= q
        q += 1
    if n > 1 and n not in f: f.append(n)
    return f

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

def run(args):
    p, expo, seed = args
    rng = np.random.default_rng(seed)
    chi = legendre_table(p); sp = np.sqrt(p)
    k = int(np.floor(p ** expo))
    res = {"p": p, "expo": expo, "k": k}
    # random
    rr = [lam_extremes(chi, rng.choice(p, k, replace=False))[1] / sp for _ in range(10)]
    res["random_max"] = max(rr)
    # interval
    res["interval"] = lam_extremes(chi, np.arange(k))[1] / sp
    # subgroups (both signs: lambda_min of H equals -lambda_max of nH)
    sg = []
    for d, H in subgroup_cands(p, k):
        lo, hi = lam_extremes(chi, H); sg.append((d, max(hi, -lo) / sp))
    res["subgroups"] = sg
    # alternating projection attack + local search refinement
    t0 = time.time()
    lam, S = alt_proj(chi, k, rng)
    res["altproj"] = lam / sp
    S2, lam2 = local_search(chi, S, iters=60 if p < 20000 else 15, rng=rng)
    res["altproj_ls"] = lam2 / sp
    # local search from random start
    S3, lam3 = local_search(chi, rng.choice(p, k, replace=False), iters=60 if p < 20000 else 15, rng=rng)
    res["random_ls"] = lam3 / sp
    res["best_S"] = sorted(map(int, S2 if lam2 >= lam3 else S3))
    res["best"] = max(lam2, lam3) / sp
    res["time"] = time.time() - t0
    return res

if __name__ == "__main__":
    targets = [float(x) for x in sys.argv[1].split(",")]
    expos = [float(x) for x in sys.argv[2].split(",")]
    out = sys.argv[3]
    ps = primes_1mod4_near(targets)
    jobs = [(p, e, 1000 * i + j) for i, p in enumerate(ps) for j, e in enumerate(expos)]
    with Pool(8) as pool:
        results = pool.map(run, jobs, chunksize=1)
    json.dump(results, open(out, "w"))
    for r in results:
        print(r["p"], r["expo"], r["k"], "rand %.3f int %.3f altp %.3f altls %.3f rls %.3f best %.3f sg %s t=%.0fs" % (
            r["random_max"], r["interval"], r["altproj"], r["altproj_ls"], r["random_ls"], r["best"],
            [(d, round(x, 3)) for d, x in r["subgroups"]][:4], r["time"]))
