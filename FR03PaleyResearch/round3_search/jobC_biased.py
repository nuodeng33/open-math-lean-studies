"""Job C: 'biased primes' (chi(q)=+1 for all primes q < n_p, n_p = least non-residue large).
These are the primes where short structured sets are most coherent. Track interval / flat-GAP rho at fixed alpha.
Also compare with the frequency-side prediction: rho(I_L) >= Fejer-weighted mean of chi near 0 at scale p/L."""
import numpy as np, json, math, sys, time
from multiprocessing import Pool
from lib3 import *

def sieve(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = False
    return s

def least_nonres(p, smallprimes):
    for q in smallprimes:
        if pow(int(q), (p - 1) // 2, p) != 1: return int(q)
    return 10**9

def fejer_mean(c, L, p):
    # (1/p) sum_b chi(b) F_L(b/p): Rayleigh of constant vector on [0,L) / sqrt p, computed directly
    h = np.arange(1, L)
    return (2 * np.sum((1 - h / L) * c[h])) / math.sqrt(p)

def task(p):
    c = legendre(p); out = dict(p=p); K = Kernel(c)
    for a in (0.55, 0.6, 0.65, 0.7):
        H = int(round(p ** a)); lm, ln = toeplitz_extremes(c, H)
        out['int%.2f' % a] = lm / p ** .5; out['fej%.2f' % a] = fejer_mean(c, H, p)
        # flat GAP2 {x + b*m: x<H/2, b in {0,1}} with best of 8 random m
        if p < 3e6:
            rng = np.random.default_rng(p); best = 0
            for t in range(4):
                m = int(rng.integers(2, p - 1)); S = gap(p, [1, m], [H // 2, 2])
                best = max(best, K.top(S, tol=1e-5)[0] / p ** .5)
            out['gap2f%.2f' % a] = best
    return out

if __name__ == '__main__':
    N = int(float(sys.argv[1])); s = sieve(N); P = np.nonzero(s)[0]
    small = P[P < 200]
    cand = P[(P % 8 == 1)]
    recs = []; best = 0
    # record-setting least non-residue (p = 1 mod 8 => 2 is a residue; need p=1 mod 4 anyway)
    for p in cand:
        if p < 1000: continue
        n = least_nonres(int(p), small)
        if n > best or n >= 37: recs.append((int(p), n)); best = max(best, n)
    print('biased primes found:', len(recs), recs[:60], flush=True)
    sel = [p for p, n in recs if n >= 23 or n == max(nn for pp, nn in recs if pp <= p)]
    sel = sorted(set(sel))[:80]
    with Pool(int(sys.argv[2])) as pool, open('data_biasedC.jsonl', 'w') as fo:
        for d in pool.imap_unordered(task, sel):
            d['nonres'] = dict(recs)[d['p']]
            fo.write(json.dumps(d) + '\n'); fo.flush()
            print(json.dumps({k: (round(v, 3) if isinstance(v, float) else v) for k, v in d.items()}), flush=True)
