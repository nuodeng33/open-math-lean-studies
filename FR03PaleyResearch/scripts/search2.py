"""Stronger adversarial search (evidence only).
For each p and size k: several alternating-projection restarts (sparse vectors with
Fourier support on Q, i.e. near the +sqrt(p) eigenspace of A), then swap local search
maximizing lambda_max(A_S).  Reports rho = lambda_max/sqrt(p) and kappa of the
dilated support n*S (n a non-residue) including the infinity column.
Usage: python3 search2.py p1,p2,... spec1,spec2 out.json NPROC
  spec 'c2.0' means k = round(2.0 sqrt p); spec 'a0.6' means k = floor(p^0.6)
"""
import numpy as np, json, sys, time
from multiprocessing import Pool
from paley import *
from search import alt_proj, top_eig

def ls_full(chi, S, max_iters, rng, ncand=8, nrem=4):
    p = len(chi); S = list(map(int, S)); inS = np.zeros(p, bool); inS[S] = True
    lam, v = top_eig(chi_matrix(chi, S)); it = 0
    for it in range(max_iters):
        cand = np.flatnonzero(~inS)
        rows = chi[(cand[:, None] - np.array(S)[None, :]) % p].astype(np.float32)
        sc = np.abs(rows @ v.astype(np.float32))
        order = np.argsort(-sc)[:ncand]
        improved = False
        for ci in order:
            x = int(cand[ci])
            for ri in np.argsort(np.abs(v))[:nrem]:
                T = S.copy(); T[ri] = x
                lam2, v2 = top_eig(chi_matrix(chi, T))
                if lam2 > lam + 1e-9:
                    inS[S[ri]] = False; inS[x] = True; S, lam, v = T, lam2, v2; improved = True; break
            if improved: break
        if not improved: break
    return S, lam, it

def run(args):
    p, spec, seed, restarts, iters = args
    rng = np.random.default_rng(seed); chi = legendre_table(p); sp = np.sqrt(p)
    k = int(round(float(spec[1:]) * sp)) if spec[0] == 'c' else int(np.floor(p ** float(spec[1:])))
    t0 = time.time(); best = (-1, None)
    for r in range(restarts):
        lam, S = alt_proj(chi, k, rng, iters=300)
        if lam > best[0]: best = (lam, S)
    lam_ap = best[0]
    S, lam, nit = ls_full(chi, best[1], iters, rng)
    # kappa of dilated support with infinity column
    n = next(a for a in range(2, p) if chi[a] == -1)
    nS = sorted((n * np.array(S)) % p)
    w = gram_eigs(chi, nS, with_inf=True)
    return {"p": p, "spec": spec, "k": k, "rho_altproj": lam_ap / sp, "rho": lam / sp, "ls_iters": nit,
            "sigma_min2_inf": float(w[0]), "sigma_max2_inf": float(w[-1]), "kappa_inf": float(np.sqrt(w[-1] / w[0])),
            "S": list(map(int, sorted(S))), "time": time.time() - t0}

if __name__ == "__main__":
    ps = primes_1mod4_near([float(x) for x in sys.argv[1].split(",")])
    specs = sys.argv[2].split(","); out = sys.argv[3]; nproc = int(sys.argv[4])
    restarts = int(sys.argv[5]) if len(sys.argv) > 5 else 6
    iters = int(sys.argv[6]) if len(sys.argv) > 6 else 400
    jobs = [(p, s, 7919 * i + j, restarts, iters) for i, p in enumerate(ps) for j, s in enumerate(specs)]
    jobs.sort(key=lambda j: -j[0])
    with Pool(nproc) as pool:
        res = []
        for r in pool.imap_unordered(run, jobs):
            res.append(r); json.dump(res, open(out, "w"))
            print(r["p"], r["spec"], r["k"], "altproj %.3f  ls %.3f (%d it)  kappa_inf %.3f  %.0fs" % (
                r["rho_altproj"], r["rho"], r["ls_iters"], r["kappa_inf"], r["time"]), flush=True)
