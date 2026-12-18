"""Round 2 counterexample search (evidence only).
(1) Structured families at k = round(c*sqrt p):
    Q-interval     : first k quadratic residues in [1,p)
    QQ-run         : first k x with chi(x)=chi(x+1)=1
    squares        : {t^2 : 1<=t<=T} (first k distinct)
    geometric      : {g^i : 0<=i<k} (g primitive root)  [multiplicative interval]
    GAP2(m)        : {a + b*m : a<L1, b<L2}, L1*L2 >= k, many m   [rank-2 GAP, high energy, not covered by repo]
    interval-union : r intervals with random distinct steps
(2) Simulated annealing (swap moves, Metropolis on lambda_max), seeded by the best set found
    among the structured sets and the round-1 search (data/search3.json).
rho(S) = max(lambda_max(A_S), -lambda_min(A_S))/sqrt p  (the second covers the dilate nS).
"""
import numpy as np, json, sys, time, math, random, os
GAPTRIALS = int(os.environ.get("GAPTRIALS", "12"))
from scipy.sparse.linalg import eigsh
from paley import legendre_table

def rho_of(chi, S):
    S = np.asarray(sorted(set(int(x) % len(chi) for x in S)))
    M = chi[(S[:, None] - S[None, :]) % len(chi)].astype(float)
    w = np.linalg.eigvalsh(M)
    return max(w[-1], -w[0]) / math.sqrt(len(chi)), len(S)

def primroot(p):
    fac = []; n = p - 1; d = 2
    while d * d <= n:
        if n % d == 0:
            fac.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: fac.append(n)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac): return g

def families(p, chi, k, rng):
    out = {}
    out["Q-interval"] = [x for x in range(1, p) if chi[x] == 1][:k]
    out["QQ-run"] = [x for x in range(1, p - 1) if chi[x] == 1 and chi[x + 1] == 1][:k]
    sq = []; seen = set(); t = 1
    while len(sq) < k: 
        v = t * t % p
        if v not in seen: seen.add(v); sq.append(v)
        t += 1
    out["squares"] = sq
    g = primroot(p); out["geometric"] = [pow(g, i, p) for i in range(k)]
    best = (-1, None)
    for L2 in [2, 3, 4, 6, 8, int(math.sqrt(k)), int(math.sqrt(k)) * 2]:
        L1 = -(-k // L2)
        for _ in range(GAPTRIALS):
            m = rng.randrange(2, p - 1)
            S = [(a + b * m) % p for a in range(L1) for b in range(L2)][:k]
            r, _ = rho_of(chi, S)
            if r > best[0]: best = (r, S)
    out["GAP2(best of 84)"] = best[1]
    best = (-1, None)
    for r_ in [2, 3, 4, 8]:
        for _ in range(10):
            S = []; L = -(-k // r_)
            for j in range(r_):
                a = rng.randrange(p); d = rng.randrange(1, p)
                S += [(a + d * l) % p for l in range(L)]
            r, _ = rho_of(chi, S[:k])
            if r > best[0]: best = (r, S[:k])
    out["interval-union(best of 40)"] = best[1]
    return out

def anneal(chi, S0, iters, T0, rng, sample=1500):
    p = len(chi); S = list(dict.fromkeys(int(x) % p for x in S0)); k = len(S)
    Sset = set(S)
    def top(S, v0=None):
        S_ = np.array(S); M = chi[(S_[:, None] - S_[None, :]) % p].astype(float)
        w, V = np.linalg.eigh(M)
        if -w[0] > w[-1]: return -w[0], -1.0, V[:, 0]
        return w[-1], 1.0, V[:, -1]
    lam, M, v = top(S); best = (lam, S[:]); sgn_rng = rng
    for it in range(iters):
        T = T0 * (1 - it / iters)
        # choose removal among the 10 smallest |v|
        idx = np.argsort(np.abs(v))[:10]; i = int(idx[rng.randrange(10)])
        cand = rng.sample(range(p), min(sample, p))
        cand = [c for c in cand if c not in Sset]
        Sa = np.array(S); C = np.array(cand)
        sign = M
        B = sign * chi[(C[:, None] - Sa[None, :]) % p].astype(float)
        sc = (B @ v - B[:, i] * v[i]) ** 2
        x = int(C[int(np.argmax(sc))])
        S2 = S[:]; S2[i] = x
        lam2, M2, v2 = top(S2)
        if lam2 >= lam or rng.random() < math.exp((lam2 - lam) / max(T, 1e-9)):
            Sset.discard(S[i]); Sset.add(x); S, lam, M, v = S2, lam2, M2, v2
            if lam > best[0]: best = (lam, S[:])
    return best[0] / math.sqrt(p), best[1]

if __name__ == "__main__":
    ps = [int(x) for x in sys.argv[1].split(",")]; c = float(sys.argv[2]); iters = int(sys.argv[3])
    R3 = json.load(open("../data/search3.json")); out = []
    for p in ps:
        t0 = time.time(); rng = random.Random(p); chi = legendre_table(p); k = int(round(c * math.sqrt(p)))
        fam = families(p, chi, k, rng); res = {}
        for name, S in fam.items():
            res[name] = rho_of(chi, S)[0]
        prev = [r for r in R3 if r["p"] == p and r["spec"] == "c2.0"]
        seeds = [(res[n], fam[n], n) for n in fam]
        if prev: seeds.append((prev[0]["rho"], prev[0]["S"], "round1"))
        seeds.sort(key=lambda s: -s[0])
        T0 = 0.02 * math.sqrt(p)
        best = (-1, None, None)
        for r0, S0, name in seeds[:2]:
            ra, Sa = anneal(chi, S0, iters, T0, rng)
            if ra > best[0]: best = (ra, Sa, name)
        line = {"p": p, "k": k, "families": res, "round1": prev[0]["rho"] if prev else None,
                "anneal_rho": best[0], "anneal_seed": best[2], "S": sorted(best[1]), "secs": time.time() - t0}
        out.append(line)
        print(json.dumps({kk: vv for kk, vv in line.items() if kk != "S"}), flush=True)
        json.dump(out, open("../data/struct_anneal_c%g.json" % c, "w"))
