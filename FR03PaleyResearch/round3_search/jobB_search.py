"""Job B: FFT-guided swap local search at fixed size exponents, Paley vs control, p up to ~2e5.
Output: data_searchB.jsonl (+ best Paley sets)."""
import numpy as np, json, sys, time, math
from multiprocessing import Pool
from lib3 import *

def task(args):
    p, kern, a, run = args
    c = legendre(p) if kern == 'paley' else control_kernel(p, 1000 + p)
    K = Kernel(c); rng = np.random.default_rng(hash((p, kern, a, run)) % 2**32)
    k = int(round(2 * p ** .5)) if a == 'c2' else int(round(p ** a))
    tl = 20 + 220 * min(1.0, p / 2e5)
    if run == 0: S0 = rng.choice(p, k, replace=False); seed = 'random'
    elif run == 1:
        L2 = max(2, int(round(k ** .5))); m = int(rng.integers(2, p - 1))
        S0 = gap(p, [1, m], [k // L2 + 1, L2])[:k]; seed = 'GAP2'
        if len(S0) < k: S0 = np.unique(np.concatenate([S0, rng.choice(p, k, replace=False)]))[:k]
    else:
        Q = np.nonzero(c == 1)[0] if kern == 'paley' else np.arange(1, p)
        S0, _ = bohr_trunc(K, k, rng.choice(Q, size=4, replace=False), rng); seed = 'bohr4'
    t0 = time.time()
    lam0, _ = K.top(S0)
    lam, S = local_search(K, S0, iters=100000, rng=rng, time_limit=tl)
    return dict(kern=kern, p=p, alpha=a, k=k, run=run, seed=seed, rho0=lam0 / p**.5, rho=lam / p**.5,
                secs=time.time() - t0, S=[int(x) for x in S] if kern == 'paley' else None)

if __name__ == '__main__':
    ps = [prime_1mod4_at_least(x) for x in (1009, 2003, 4001, 10007, 20021, 50021, 100049, 200017)]
    tasks = [(p, kn, a, r) for p in ps for a in ('c2', 0.55, 0.6, 0.65, 0.7) for kn in ('paley', 'control') for r in range(3)]
    tasks.sort(key=lambda t: -t[0])  # big first for load balance
    fo = open('data_searchB.jsonl', 'a')
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 5) as pool:
        for d in pool.imap_unordered(task, tasks):
            fo.write(json.dumps(d) + '\n'); fo.flush()
            print(d['kern'], d['p'], d['alpha'], d['k'], d['seed'], 'rho0 %.3f rho %.3f (%.0fs)' % (d['rho0'], d['rho'], d['secs']), time.ctime(), flush=True)
