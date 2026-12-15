"""Exact (rational/integer) certificates for numerical claims about specific supports.
For a support S (from search output) we certify L <= lambda_max(A_S) <= U with
  * L: exact Rayleigh quotient of an integer vector (Fraction arithmetic),
  * U: U*I - A_S positive definite, checked by fraction-free Bareiss elimination
       (all leading principal minors > 0), with U = a/q rational.
Then rho(S) = lambda_max/sqrt(p) is certified in [L/sqrt p, U/sqrt p] (compared via squares).
No floating point enters the final verdict.  Usage: python3 certify.py search3.json PMAX
"""
import json, sys
from fractions import Fraction
import numpy as np

def legendre(p):
    sq = set((i * i) % p for i in range(1, p))
    return [0] + [1 if i in sq else -1 for i in range(1, p)]

def bareiss_pd(M):
    """M: integer symmetric matrix (list of lists). True iff all leading minors > 0."""
    n = len(M); A = [row[:] for row in M]; prev = 1
    for k in range(n):
        if A[k][k] <= 0: return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return True

def certify(p, S):
    chi = legendre(p); k = len(S)
    A = [[chi[(x - y) % p] for y in S] for x in S]
    w, V = np.linalg.eigh(np.array(A, float)); lam = w[-1]
    v = [int(round(1000 * t)) for t in V[:, -1]]
    num = sum(v[i] * A[i][j] * v[j] for i in range(k) for j in range(k))
    L = Fraction(num, sum(t * t for t in v))
    q = 1000; a = int(np.ceil((lam + 1e-3) * q))
    U = Fraction(a, q)
    ok = bareiss_pd([[(a if i == j else 0) - q * A[i][j] for j in range(k)] for i in range(k)])
    # compare with sqrt(p) exactly: rho >= L/sqrt p etc.  report squares
    return {"p": p, "k": k, "L": float(L), "U": float(U), "U_certified": ok,
            "rho_lower": float(L) / p ** 0.5, "rho_upper": float(U) / p ** 0.5,
            "rho_lower_sq_exact": str(L * L / p), "rho_upper_sq_exact": str(U * U / p)}

if __name__ == "__main__":
    R = json.load(open(sys.argv[1])); pmax = int(sys.argv[2]); out = []
    for r in sorted(R, key=lambda r: (r["p"], r["spec"])):
        if r["p"] > pmax: continue
        c = certify(r["p"], r["S"]); c["spec"] = r["spec"]; out.append(c)
        print(c["p"], c["spec"], c["k"], "rho in [%.4f, %.4f] certified=%s" % (c["rho_lower"], c["rho_upper"], c["U_certified"]), flush=True)
    json.dump(out, open(sys.argv[1].replace(".json", "_certificates.json"), "w"), indent=1)
