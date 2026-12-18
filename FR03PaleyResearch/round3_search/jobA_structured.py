"""Job A: exact spectra of structured families, Paley vs random-circulant control, p up to 1e6.
Output: data_structA.jsonl (one record per (kernel,p,alpha,family,trial))."""
import numpy as np, json, sys, time, math
from multiprocessing import Pool
from lib3 import *
ALPHAS = [0.55, 0.6, 0.65, 0.7]

def interval_task(args):
    p, kern = args
    c = legendre(p) if kern == 'paley' else control_kernel(p, 1000 + p)
    out = []
    for a in ALPHAS + [0.75, 0.8]:
        H = int(round(p ** a))
        lm, ln = toeplitz_extremes(c, H)
        out.append(dict(kern=kern, p=p, alpha=a, k=H, fam='interval', rho_max=lm / p**.5, rho_min=-ln / p**.5))
    return out

def struct_task(args):
    p, kern, a = args
    c = legendre(p) if kern == 'paley' else control_kernel(p, 1000 + p)
    K = Kernel(c); rng = np.random.default_rng(p * 7 + int(a * 100))
    k = int(round(p ** a)); out = []; sp = p ** .5
    ntr = 12 if p < 1e5 else (6 if p < 4e5 else 3)
    def rec(fam, S, **kw):
        lam, _ = K.top(S, tol=1e-5)
        d = dict(kern=kern, p=p, alpha=a, k=len(S), fam=fam, rho=lam / sp); d.update(kw); out.append(d)
    for d in (2, 3, 4):
        for t in range(ntr):
            gens = [1] + [int(g) for g in rng.integers(2, p - 1, size=d - 1)]
            sides = [max(2, int(round(k ** (1 / d))))] * d
            sides[0] = max(2, k // int(np.prod(sides[1:])))
            rec('GAP%d' % d, gap(p, gens, sides), gens=gens, sides=sides)
    # flat rank-2 GAP: L2 small (2,4,8)
    for L2 in (2, 4, 8):
        for t in range(ntr):
            m = int(rng.integers(2, p - 1)); rec('GAP2_L2=%d' % L2, gap(p, [1, m], [k // L2, L2]), m=m)
    for nf in (2, 4, 8):
        for t in range(ntr):
            Q = np.nonzero(c == 1)[0] if kern == 'paley' else np.arange(1, p)
            fr = rng.choice(Q, size=nf, replace=False)
            S, _ = bohr_trunc(K, k, fr, rng); rec('bohr%d' % nf, S)
    # clique neighbourhood: m chosen so that |N| ~ k
    m = max(1, int(round(math.log2(p / k))))
    for t in range(min(ntr, 6)):
        C, N = clique_nbhd(c, m, rng)
        if len(N) >= 4: rec('cliqueNbhd', N, m=len(C), size_alpha=math.log(len(N)) / math.log(p))
    # random k-set baseline
    for t in range(3): rec('random', rng.choice(p, k, replace=False))
    return out

if __name__ == '__main__':
    fo = open('data_structA.jsonl', 'a')
    ip = sorted(set(prime_1mod4_at_least(x) for x in np.geomspace(1000, 1.0e6, 60)))
    sp_ = sorted(set(prime_1mod4_at_least(x) for x in np.geomspace(1000, 1.0e6, 13)))
    tasks1 = [(p, kn) for p in ip for kn in ('paley', 'control')]
    tasks2 = [(p, kn, a) for p in sp_ for a in ALPHAS for kn in ('paley', 'control')]
    tasks2.sort(key=lambda t: t[0])
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 3) as pool:
        for res in pool.imap_unordered(interval_task, tasks1):
            for d in res: fo.write(json.dumps(d) + '\n')
            fo.flush()
        print('intervals done', time.ctime(), flush=True)
        for res in pool.imap_unordered(struct_task, tasks2):
            for d in res: fo.write(json.dumps(d) + '\n')
            fo.flush()
            print('struct', res[0]['kern'], res[0]['p'], res[0]['alpha'], 'best', max(r['rho'] for r in res), time.ctime(), flush=True)
