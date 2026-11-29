"""Numerical reconnaissance for boundary failures of the positive-polynomial ansatz."""
from itertools import permutations,combinations
from search import LOCAL_PACKAGES
import numpy as np
from scipy.optimize import least_squares


def probe(samples=12):
    rng=np.random.default_rng(1114)
    perms=np.array(list(permutations(range(4))))
    sig=np.array([(-1)**sum(pp[i]>pp[j] for i,j in combinations(range(4),2)) for pp in perms])
    powers=np.column_stack((perms[:,0], perms[:,:2].sum(axis=1)-1, perms[:,:3].sum(axis=1)-3))
    for missing in range(4):
        inds=np.array([i for i in range(4) if i!=missing])
        def residual(v):
            r=v[:3]
            # Scale nodes so largest is 1; all ratios stay strictly inside (0,1).
            c=np.array([r.prod(),r[1]*r[2],r[2],1.0])
            a=np.r_[np.exp(v[3:]),1.0]
            pt=c[:,None]**inds[None,:]*a
            z=pt.sum(axis=1)/(pt @ (inds+1))
            wgt=sig*np.prod(r**powers,axis=1)
            v4=(perms+1)*z
            triples=np.sum(v4.prod(axis=1)[:,None]/v4,axis=1)
            return np.array([(wgt@(v4.sum(axis=1)-4))/(4*wgt.sum()),
                             (wgt@(triples-4))/(4*wgt.sum()), 24*z.prod()-1])
        best=None
        for _ in range(samples):
            v0=np.r_[rng.uniform(.09,.77,3),rng.uniform(-4,4,2)]
            lower=[.025]*3+[-12]*2
            upper=[.86]*3+[12]*2
            res=least_squares(residual,v0,bounds=(lower,upper),
                max_nfev=160,ftol=2e-12,xtol=2e-12,gtol=2e-12)
            norm=float(np.linalg.norm(res.fun,np.inf))
            if best is None or norm<best[0]:best=norm,res.x
            if norm<1e-9:break
        print("omitted exponent",missing+1,"best residual",best[0],"r1,r2,r3,log parameters",best[1].tolist(),flush=True)


if __name__=="__main__":probe()
