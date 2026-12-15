"""Exact rho_K for tiny p by exhaustive enumeration (translation symmetry: 0 in S).
Used only to calibrate the heuristic search.  Usage: python3 exhaustive.py p k"""
import numpy as np, itertools, sys, json
from math import comb
from paley import legendre_table
from search2 import ls_full
from search import alt_proj
p, k = int(sys.argv[1]), int(sys.argv[2])
chi = legendre_table(p).astype(np.float64)
best = -1; bestS = None; chunk = []
def flush(chunk):
    global best, bestS
    S = np.array(chunk)                                  # (m, k)
    M = chi[(S[:, :, None] - S[:, None, :]) % p]
    w = np.linalg.eigvalsh(M)[:, -1]
    i = int(np.argmax(w))
    if w[i] > best: best, bestS = float(w[i]), S[i].tolist()
for c in itertools.combinations(range(1, p), k - 1):
    chunk.append((0,) + c)
    if len(chunk) == 200000: flush(chunk); chunk = []
if chunk: flush(chunk)
rng = np.random.default_rng(0)
chi8 = legendre_table(p)
heur = -1
for r in range(10):
    lam, S = alt_proj(chi8, k, rng, iters=300)
    S2, lam2, _ = ls_full(chi8, S, 3000, rng)
    heur = max(heur, lam2)
out = {"p": p, "k": k, "exact_rho": best / np.sqrt(p), "argmax": bestS, "heuristic_rho": heur / np.sqrt(p)}
print(json.dumps(out)); open(f"../data/exhaustive_{p}_{k}.json", "w").write(json.dumps(out))
