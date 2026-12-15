"""Sanity check of results_round3.md Lemma 5.1 / 5.2 (evidence, not proof).
For P = {a + d l : 0<=l<H} and the Fejer-type majorant w (w = (H+1)/H on P), compute
  D = sum_z w(z),  Wmax = max_{x != x' in X} |sum_z w(z) chi(x-z) chi(x'-z)|   (X random sample)
and compare with W**(H) = 2(H+1)/p + 2*sqrt(2)*sqrt(p)*sqrt((H+1)/H)   (round-3 fix F0, Cauchy-Schwarz + Parseval;
the earlier W*(H) = 2(H+1)/p + 4*sqrt(2)*sqrt(p)*sqrt((H+1)/H) + 8(H+1)/sqrt(p) is also printed).
Also checks sum_t |w^(t)| <= p*sqrt(2(H+1)/H) by FFT.
Then for T (random, and greedy-adversarial) check ||A_{T,P}||^2 <= 2(H+1) + (|T|-1) W*."""
import numpy as np, math, random, sys
from paley import legendre_table

def run(p, alpha, nT, seed=1):
    rng = random.Random(seed); chi = legendre_table(p).astype(float)
    H = int(p ** alpha); a = rng.randrange(p); d = rng.randrange(1, p)
    n = np.arange(-H, 2 * H)
    # omega(n) = #{u in [0,2H), v in [0,H]: u - v = n}/H
    om = np.array([max(0, min(2 * H - 1, k + H) - max(0, k) + 1) for k in n]) / H
    w = np.zeros(p); w[(a + d * n) % p] = om
    P = (a + d * np.arange(H)) % p
    assert np.all(w[P] >= 1 - 1e-12) and abs(w.sum() - 2 * (H + 1)) < 1e-6
    Wold = 2 * (H + 1) / p + 4 * math.sqrt(2) * math.sqrt(p) * math.sqrt((H + 1) / H) + 8 * (H + 1) / math.sqrt(p)
    Wstar = 2 * (H + 1) / p + 2 * math.sqrt(2) * math.sqrt(p) * math.sqrt((H + 1) / H)
    L1 = np.abs(np.fft.fft(w)).sum(); L1b = p * math.sqrt(2 * (H + 1) / H)
    assert L1 <= L1b * (1 + 1e-9)
    X = np.array(rng.sample(range(p), 300))
    z = np.arange(p)
    M = chi[(X[:, None] - z[None, :]) % p]            # |X| x p
    C = (M * w[None, :]) @ M.T
    np.fill_diagonal(C, 0); Wmax = np.abs(C).max()
    # random T and greedy adversarial T (maximise ||A_{T,P}||)
    def norm2(T):
        A = chi[(np.array(T)[:, None] - P[None, :]) % p]; return np.linalg.norm(A, 2) ** 2
    Tr = rng.sample(range(p), nT)
    cand = rng.sample(range(p), 3000); T = [cand[0]]
    for _ in range(nT - 1):
        A = chi[(np.array(T)[:, None] - P[None, :]) % p]
        u, s, vt = np.linalg.svd(A, full_matrices=False); v = vt[0]
        sc = np.abs(chi[(np.array(cand)[:, None] - P[None, :]) % p] @ v)
        for i in np.argsort(-sc):
            if cand[i] not in T: T.append(cand[i]); break
    bound = 2 * (H + 1) + (nT - 1) * Wstar
    print(f"p={p} H={H} sum|w^|={L1:.0f}<=p*sqrt(2(H+1)/H)={L1b:.0f} | D=2(H+1)={2*(H+1)} Wmax(sample)={Wmax:.1f} W**={Wstar:.1f} (old W*={Wold:.1f}) ratio={Wmax/Wstar:.3f} | |T|={nT}: "
          f"random {norm2(Tr):.0f}, greedy {norm2(T):.0f} <= bound {bound:.0f}; greedy/p={norm2(T)/p:.3f}", flush=True)

if __name__ == "__main__":
    for p, nT in [(10009, 21), (40009, 43), (100049, 68)]:   # |T| ~ tau_1*sqrt(p), tau_1 = 0.2168
        run(p, 9 / 16, nT)
