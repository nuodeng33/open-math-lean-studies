# Full scans at p=10009: rho_cross over all steps d (bucketed by height H(d)) and over all shifts a for a few high-height d.
import numpy as np, math, json, time
import scipy.linalg as sl
from cross_numerics_lib import legendre_table, height
p=10009; g=legendre_table(p)
H=np.array([0]+[height(d,p) for d in range(1,p)])
def nrm(L,a,d):
    i=np.arange(L)[:,None]; j=np.arange(L)[None,:]
    return sl.svdvals(g[(a+i-d*j)%p])[0]/math.sqrt(p)
out=open("scan2.jsonl","w")
rng=np.random.default_rng(7)
for al,as_ in [(0.6,[0,int(rng.integers(p))]),(0.7,[0])]:
    L=int(round(p**al)); R=np.zeros((p,len(as_)))
    for d in range(1,p):
        for k,a in enumerate(as_): R[d,k]=nrm(L,a,d)
    m=R[1:].max(axis=1); Hd=H[1:]
    rec=dict(p=p,alpha=al,L=L,rm=2*math.sqrt(L/p),m4=(2*L**3)**0.25/math.sqrt(p))
    for lo,hi in [(1,1),(2,10),(11,31),(32,10**9)]:
        sel=(Hd>=lo)&(Hd<=hi)
        if sel.any():
            idx=np.argmax(np.where(sel,m,-1)); rec[f"H{lo}-{hi}"]=dict(n=int(sel.sum()),max=float(m[idx]),argd=int(idx+1),mean=float(m[sel].mean()))
    # sup over all a for the 3 highest-height steps
    top=np.argsort(-Hd)[:3]+1
    rec["sup_a"]=[]
    for d in top:
        vals=np.array([nrm(L,a,int(d)) for a in range(p)])
        rec["sup_a"].append(dict(d=int(d),H=int(H[d]),max_over_a=float(vals.max()),mean=float(vals.mean()),q999=float(np.quantile(vals,0.999))))
    out.write(json.dumps(rec)+"\n"); out.flush(); print(rec,flush=True)
