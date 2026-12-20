"""||A_I||/sqrt p for intervals I=[0,H) (Toeplitz), H = p^alpha.  Evidence only.
By translation/dilation invariance this covers every arithmetic progression of length H
(an AP {a+dl} gives chi(d) * Toeplitz)."""
import numpy as np, sys, json
from multiprocessing import Pool
from scipy.sparse.linalg import LinearOperator, eigsh
from paley import legendre_table, primes_1mod4_near

def toeplitz_norm(chi, H):
    p = len(chi)
    h = np.arange(-(H - 1), H)
    c = chi[h % p].astype(float)                     # c[h + H - 1] = chi(h)
    n = 1 << int(np.ceil(np.log2(3 * H)))
    C = np.fft.rfft(c, n)
    def mv(x):
        y = np.fft.irfft(C * np.fft.rfft(x.ravel(), n), n)
        return y[H - 1:2 * H - 1]
    if H <= 1500:
        idx = np.arange(H); M = chi[(idx[:, None] - idx[None, :]) % p].astype(float)
        w = np.linalg.eigvalsh(M); return w[-1], w[0]
    op = LinearOperator((H, H), matvec=mv, dtype=float)
    lmax = eigsh(op, k=1, which="LA", tol=1e-6, return_eigenvectors=False)[0]
    lmin = eigsh(op, k=1, which="SA", tol=1e-6, return_eigenvectors=False)[0]
    return lmax, lmin

def work(args):
    p, alphas = args; chi = legendre_table(p); out = []
    for a in alphas:
        H = int(p ** a)
        if H < 2 or H >= p: continue
        lmax, lmin = toeplitz_norm(chi, H)
        out.append({"p": p, "alpha": a, "H": H, "rho_max": lmax / np.sqrt(p), "rho_min": -lmin / np.sqrt(p)})
    return out

if __name__ == "__main__":
    targets = np.geomspace(200, 1.2e5, 24)
    ps = primes_1mod4_near(targets)
    alphas = [0.5, 0.5625, 0.6, 0.7, 0.8]
    flat = []
    for p in ps:
        rr = work((p, alphas)); flat += rr
        print(p, " ".join("a%.4g:%.3f" % (r["alpha"], max(r["rho_max"], r["rho_min"])) for r in rr), flush=True)
        json.dump(flat, open("../data/intervals.json", "w"))
    json.dump(flat, open("../data/intervals.json", "w"))
    for a in alphas:
        rows = [r for r in flat if r["alpha"] == a]
        print(a, " ".join("%d:%.2f" % (r["p"], max(r["rho_max"], r["rho_min"])) for r in rows))
