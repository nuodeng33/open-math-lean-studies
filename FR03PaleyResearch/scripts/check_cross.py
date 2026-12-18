"""Sanity check (evidence) for Theorem D: cross block between an AP and an arbitrary set."""
import numpy as np
from paley import *
rng=np.random.default_rng(1)
for p in [1009,4001,10009,40009]:
    p=primes_1mod4_near([p])[0]; chi=legendre_table(p); sp=np.sqrt(p)
    H=int(p**0.5625); d=int(rng.integers(1,p)); a=int(rng.integers(0,p))
    P=(a+d*np.arange(H))%p
    W=1+2*sp*(1+np.log(p))
    # worst shifted correlation over random pairs
    worst=0
    for _ in range(300):
        x,y=rng.choice(p,2,replace=False)
        s=np.sum(chi[(x-P)%p].astype(int)*chi[(y-P)%p])
        worst=max(worst,abs(s))
    t=int(0.25*sp/(1+np.log(p)))
    T=rng.choice(np.setdiff1d(np.arange(p),P),t,replace=False)
    M=chi[(T[:,None]-P[None,:])%p].astype(float)
    nM=np.linalg.norm(M,2)
    S=np.concatenate([P,T]); lo,hi=lam_extremes(chi,S); loP,hiP=lam_extremes(chi,P)
    print(p,"H",H,"|T|",t,"max|corr| %d  W %.0f  ||M|| %.1f  bound %.1f  ||A_P||/sqrtp %.3f  ||A_S||/sqrtp %.3f"%(worst,W,nM,np.sqrt(H+(t-1)*W),max(hiP,-loP)/sp,max(hi,-lo)/sp))
