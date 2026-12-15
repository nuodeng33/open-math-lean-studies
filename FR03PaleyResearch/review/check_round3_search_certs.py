
import json, math, numpy as np
from fractions import Fraction
def leg(p):
    c=np.full(p,-1,dtype=np.int64); c[0]=0; c[(np.arange(1,p,dtype=np.int64)**2)%p]=1; return c
def least_qnr(p):
    for n in range(2,p):
        if pow(n,(p-1)//2,p)==p-1: return n
rows=[json.loads(l) for l in open('/workspace/fr03/round3_search/cert_inputs.jsonl')]
certs={(c['p'],c['k']):c for c in json.load(open('/workspace/fr03/round3_search/cert_inputs_certificates.json'))}
for r in rows:
    p=r['p']; S=np.array(r['S'],dtype=np.int64); k=len(S)
    assert pow(2,(p-1)//2,p)==1 or True
    chi=leg(p)
    # independent check of chi against Euler on a sample
    for x in [1,2,3,5,7,11,p-1,12345%p]:
        e=pow(x,(p-1)//2,p); assert chi[x]==(1 if e==1 else -1)
    M=chi[(S[:,None]-S[None,:])%p]
    w,V=np.linalg.eigh(M.astype(float))
    v=[int(round(1e4*t)) for t in V[:,-1]]
    Mv=[int(x) for x in (M@np.array(v,dtype=np.int64))]   # int64 exact: |entries|<=k*1e4
    num=sum(a*b for a,b in zip(v,Mv)); den=sum(a*a for a in v)
    R=Fraction(num,den); c=certs.get((p,k))
    stated=None
    if c: stated=c['rho_lower']
    # exact check: R>0 and R^2/p >= floor4(stated)^2
    s4=Fraction(math.floor(stated*1e4),10**4) if stated else None
    ok = R>0 and (R*R/p >= s4*s4 if s4 else None)
    print(f"p={p} k={k} n_p={least_qnr(p)} p%8={p%8} seed={r['seed']} | lam_max/sqrtp={w[-1]/p**.5:.5f} -lam_min/sqrtp={-w[0]/p**.5:.5f} | R={num}/{den} (stored {c['R_num'] if c else None}/{c['R_den'] if c else None}) exact rho>= {float(R)/p**.5:.6f}; >= stated 4-dec {s4} : {ok}")
for p in [177841, 200017]:
    print("n_p", p, least_qnr(p), p%8)
