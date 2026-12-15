
import numpy as np, time
from lib3 import *
for p in [1009, 4001]:
    K = Kernel(legendre(p)); k = round(2*p**0.5); rng=np.random.default_rng(1)
    t0=time.time(); best=0
    for rep in range(6):
        lam,S = local_search(K, rng.choice(p,k,replace=False), iters=400, rng=rng)
        best=max(best,lam/p**0.5)
    print(p,k,'best rho',round(best,4), 'time',round(time.time()-t0,1))
# toeplitz check
p=1009; c=legendre(p); H=200
M=c[(np.arange(H)[:,None]-np.arange(H)[None,:])%p].astype(float); w=np.linalg.eigvalsh(M)
print(w[-1],w[0], toeplitz_extremes(c,H))
