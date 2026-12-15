"""Job D: local search on biased primes vs nearby ordinary primes, alpha in {0.55,0.6}; seeds: interval and random.
Question: on the primes where intervals are most coherent, can local search push rho further toward 1?"""
import numpy as np, json, sys, time
from multiprocessing import Pool
from lib3 import *
def task(args):
    p, a, seed, tag = args
    c = legendre(p); K = Kernel(c); k = int(round(p ** a)); rng = np.random.default_rng(p + int(100*a))
    S0 = np.arange(k) if seed == 'interval' else (gap(p, [1, int(rng.integers(2, p - 1))], [k // int(round(k ** .5)) + 1, int(round(k ** .5))])[:k] if seed == 'GAP2' else rng.choice(p, k, replace=False))
    lam0, _ = K.top(S0); t0 = time.time()
    lam, S = local_search(K, S0, iters=10**6, rng=rng, time_limit=180)
    return dict(p=p, alpha=a, k=k, seed=seed, tag=tag, rho0=lam0/p**.5, rho=lam/p**.5, secs=time.time()-t0, S=[int(x) for x in S])
if __name__ == '__main__':
    biased = [(33049,'n19'), (87481,'n29'), (483289,'n31')]
    ordinary = [(prime_1mod4_at_least(p + 50), 'ord') for p, _ in biased]
    tasks = [(p, a, s, t) for p, t in biased + ordinary for a in (0.55, 0.6) for s in ('interval', 'GAP2')]
    with Pool(int(sys.argv[1])) as pool, open('data_biasedD.jsonl', 'w') as fo:
        for r in pool.imap_unordered(task, tasks):
            fo.write(json.dumps(r) + '\n'); fo.flush()
            print(r['p'], r['tag'], r['alpha'], r['k'], r['seed'], 'rho0 %.3f -> %.3f' % (r['rho0'], r['rho']), flush=True)
