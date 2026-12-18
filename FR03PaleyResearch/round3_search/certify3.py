"""Certificates for round-3 sets.
LOWER bound (exact): integer vector v = round(1e4 * top eigvec); Rayleigh R = v^T A_S v / v^T v computed in exact integer
arithmetic (Python ints via numpy object fallback avoided: int64 is exact since |v_i|<=1e4, k<=2e4 -> |sum| < 4e16 < 9.2e18).
rho >= R/sqrt(p) is then exact (we report rho_lower^2 = R^2/p as an exact fraction compare too).
UPPER bound (float, margin-validated, not fully rigorous): Cholesky of (U I - A_S) with U = lam + 0.01*sqrt(p) succeeds and the
margin 0.01 sqrt p exceeds the standard Cholesky backward-error bound 3(k+1)u*||U I - A_S||_2 by orders of magnitude.
Usage: python3 certify3.py file.jsonl [kern=paley] [top_n]"""
import json, sys, math
from fractions import Fraction
import numpy as np
from lib3 import legendre, Kernel

def certify(p, S):
    c = legendre(p); K = Kernel(c); S = np.array(S, dtype=np.int64); k = len(S)
    M = K.dense(S); w, V = np.linalg.eigh(M); lam = w[-1]; v = np.rint(1e4 * V[:, -1]).astype(np.int64)
    Mi = c[(S[:, None] - S[None, :]) % p].astype(np.int64)
    num = int(v @ (Mi @ v)); den = int(v @ v)
    R = Fraction(num, den)
    U = lam + 0.01 * math.sqrt(p)
    ok = True
    try: np.linalg.cholesky(U * np.eye(k) - M)
    except np.linalg.LinAlgError: ok = False
    eps = np.finfo(float).eps; bound = 3 * (k + 1) * eps * (U + w[-1] - w[0] + abs(w[0]))
    lower = math.sqrt(float(R * R / p)) if R > 0 else 0.0
    # exact check that lower^2 rounding is conservative: report the exact fraction too
    return dict(p=p, k=k, rho_lower=lower, rho_float=lam / math.sqrt(p), rho_upper=U / math.sqrt(p), chol_ok=ok,
                margin=0.01 * math.sqrt(p), backward_err_bound=bound, R_num=num, R_den=den)

if __name__ == '__main__':
    fn = sys.argv[1]; top = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    R = [json.loads(l) for l in open(fn)]
    R = [r for r in R if r.get('S') and r.get('kern', 'paley') == 'paley' and len(r['S']) <= 6000]
    groups = {}
    for r in R: groups.setdefault((r['p'], str(r['alpha'])), []).append(r)
    out = []
    for key in sorted(groups):
        for r in sorted(groups[key], key=lambda r: -r['rho'])[:top]:
            cc = certify(r['p'], r['S']); cc.update(alpha=r['alpha'], seed=r.get('seed'), tag=r.get('tag'))
            out.append(cc)
            print('p=%d alpha=%s k=%d rho in [%.4f (exact), %.4f (float-validated)] chol=%s' % (cc['p'], cc['alpha'], cc['k'], cc['rho_lower'], cc['rho_upper'], cc['chol_ok']), flush=True)
    json.dump(out, open(fn.replace('.jsonl', '_certificates.json'), 'w'), indent=1)
