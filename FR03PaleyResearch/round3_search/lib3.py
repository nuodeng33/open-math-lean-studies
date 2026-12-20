"""Round-3 counterexample search for FR-03 (evidence only, not proofs).
Core: matvec of A=(c(x-y)) on Z_p by FFT, top eigenpair of A_S, FFT-guided swap local search
('truncated power / greedy swap'), structured families, and a random-circulant CONTROL kernel."""
import numpy as np, math
from scipy.linalg import eigh
from scipy.sparse.linalg import eigsh, LinearOperator

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0: return False
        i += 2
    return True

def prime_1mod4_at_least(t):
    n = int(t)
    while not (n % 4 == 1 and is_prime(n)): n += 1
    return n

def legendre(p):
    c = -np.ones(p, dtype=np.int8); c[0] = 0
    c[(np.arange(1, (p + 1) // 2, dtype=np.int64) ** 2) % p] = 1
    return c

def control_kernel(p, seed):
    """random even +-1 sequence, c(0)=0: random symmetric circulant (control)."""
    rng = np.random.default_rng(seed)
    c = np.zeros(p, dtype=np.int8); h = np.arange(1, (p + 1) // 2)
    s = rng.choice(np.array([-1, 1], dtype=np.int8), size=len(h))
    c[h] = s; c[p - h] = s
    return c

class Kernel:
    def __init__(self, c):
        self.c = c; self.p = len(c); self.chat = np.fft.rfft(c.astype(np.float64))
    def full_matvec(self, u):  # (A u)(x) = sum_y c(x-y) u(y)
        return np.fft.irfft(np.fft.rfft(u) * self.chat, n=self.p)
    def dense(self, S):
        S = np.asarray(S, dtype=np.int64)
        return self.c[(S[:, None] - S[None, :]) % self.p].astype(np.float64)
    def top(self, S, v0=None, which='LA', tol=1e-7):
        """top (LA) or bottom (SA) eigenpair of A_S. returns lam, vec (len |S|)."""
        S = np.asarray(S, dtype=np.int64); k = len(S)
        if k <= 1200:
            M = self.dense(S)
            idx = [k - 1, k - 1] if which == 'LA' else [0, 0]
            w, V = eigh(M, subset_by_index=idx)
            return float(w[0]), V[:, 0]
        if k <= 6000:
            M = self.dense(S)
            w, V = eigsh(M, k=1, which=which, v0=v0, tol=tol, ncv=40)
            return float(w[0]), V[:, 0]
        p = self.p
        def mv(x):
            z = np.zeros(p); z[S] = np.ravel(x)
            return self.full_matvec(z)[S]
        op = LinearOperator((k, k), matvec=mv, dtype=np.float64)
        w, V = eigsh(op, k=1, which=which, v0=v0, tol=tol, ncv=40)
        return float(w[0]), V[:, 0]

def toeplitz_extremes(c, H, tol=1e-6):
    """lam_max, lam_min of A_[0,H) via FFT Toeplitz matvec."""
    p = len(c)
    if H <= 1500:
        M = c[(np.arange(H)[:, None] - np.arange(H)[None, :]) % p].astype(float)
        w = np.linalg.eigvalsh(M); return w[-1], w[0]
    n = 2 * H
    col = np.zeros(n); h = np.arange(H)
    col[:H] = c[h % p]; col[n - H + 1:] = c[(-np.arange(H - 1, 0, -1)) % p]
    # col[j] = c(j) for j<H, col[n-j]=c(-j)
    fc = np.fft.rfft(col)
    def mv(x):
        z = np.zeros(n); z[:H] = np.ravel(x)
        return np.fft.irfft(np.fft.rfft(z) * fc, n=n)[:H]
    op = LinearOperator((H, H), matvec=mv, dtype=float)
    a = eigsh(op, k=1, which='LA', tol=tol, ncv=40)[0][0]
    b = eigsh(op, k=1, which='SA', tol=tol, ncv=40)[0][0]
    return a, b

def local_search(K, S0, iters=300, rng=None, kick_every=25, kick_frac=0.05, time_limit=None):
    """Greedy FFT-guided swap search maximising lam_max(A_S) with |S| fixed.
    Swap-in score w_x^2 with w = A u (u = top eigvec embedded); swap-out smallest u_x^2.
    Returns best (lam, S)."""
    import time
    t0 = time.time(); rng = rng or np.random.default_rng()
    p = K.p; S = np.array(sorted(set(int(x) % p for x in S0)), dtype=np.int64); k = len(S)
    lam, v = K.top(S)
    if v.sum() < 0: v = -v
    best = (lam, S.copy()); r = max(1, k // 8); fails = 0
    for it in range(iters):
        if time_limit and time.time() - t0 > time_limit: break
        u = np.zeros(p); u[S] = v
        w = K.full_matvec(u); w2 = w * w; w2[S] = -1
        cand = np.argpartition(-w2, 3 * r)[:3 * r]
        inn = rng.choice(cand, size=r, replace=False) if fails else cand[np.argsort(-w2[cand])[:r]]
        out = np.argsort(v * v)[:r]
        S2 = S.copy(); S2[out] = inn
        v0 = v.copy(); v0[out] = np.sign(w[inn]) * np.abs(w[inn]) / max(lam, 1e-9)
        try:
            lam2, v2 = K.top(S2, v0=v0)
        except Exception:
            lam2, v2 = K.top(S2)
        if lam2 > lam + 1e-9:
            S, lam, v = S2, lam2, v2; fails = 0
            if lam > best[0]: best = (lam, np.sort(S.copy()))
        else:
            fails += 1; r = max(1, r // 2)
            if fails >= 4 and r == 1:
                # annealing-style kick: replace kick_frac*k of smallest entries by random points
                m = max(1, int(kick_frac * k)); out = np.argsort(v * v)[:m]
                pool = np.setdiff1d(rng.integers(0, p, size=3 * m), S)[:m]
                S = S.copy(); S[out[:len(pool)]] = pool; S = np.unique(S)
                while len(S) < k:
                    S = np.unique(np.concatenate([S, rng.integers(0, p, size=k - len(S))]))
                lam, v = K.top(S); r = max(1, k // 16); fails = 0
    return best

# ---------- structured families ----------
def gap(p, gens, sides, base=0):
    pts = np.array([base], dtype=np.int64)
    for g, L in zip(gens, sides):
        pts = (pts[:, None] + g * np.arange(L, dtype=np.int64)[None, :]).ravel() % p
    return np.unique(pts)

def bohr_trunc(K, k, freqs, rng):
    """top-k |u| points of u = sum cos(2pi b x/p + phi), b residues (u in the top eigenspace)."""
    p = K.p; x = np.arange(p)
    u = np.zeros(p)
    for b in freqs:
        u += math.sqrt(2) * np.cos(2 * np.pi * ((b * x) % p) / p + rng.uniform(0, 2 * np.pi))
    return np.argpartition(-np.abs(u), k)[:k], u

def clique_nbhd(c, m, rng, tries=200):
    """common residue-neighbourhood of a greedy random clique of size m."""
    p = len(c)
    C = [0]; mask = (c == 1)  # neighbours of 0 -> x with chi(x)=1
    cand = np.nonzero(mask)[0]
    while len(C) < m and len(cand):
        a = int(rng.choice(cand)); C.append(a)
        cand = cand[c[(cand - a) % p] == 1]
    return np.array(C), cand
