# Round-5 numerics: distinct-step cross block B(i,j)=chi(a+i-d*j), i,j in [0,L).
# Prints rho_cross = ||B||/sqrt(p) (float Lanczos / dense; a lower bound up to float error, not certified).
import numpy as np, scipy.fft as sf, scipy.linalg as sl, json, sys, time, math
from scipy.sparse.linalg import LinearOperator, svds
rng=np.random.default_rng(20261216)
def legendre_table(p):
    t=np.zeros(p,dtype=np.int8); x=np.arange(1,p,dtype=np.int64); t[(x*x)%p]=1
    g=np.where(t==1,1.0,-1.0); g[0]=0.0; return g
def height(d,p):
    # min max(|m|,n) over d = m/n mod p, 1<=n  (lattice reduction / brute over n up to sqrt(2p))
    best=p
    for n in range(1,int(math.isqrt(2*p))+2):
        m=(d*n)%p
        if m>p//2: m-=p
        best=min(best,max(abs(m),n))
    return best
def norm_cross(g,G,p,L,a,d):
    if L<=3000:
        i=np.arange(L)[:,None]; j=np.arange(L)[None,:]
        B=g[(a+i-d*j)%p].astype(np.float64)
        return sl.svdvals(B)[0] if L<=600 else svds(B,k=1,return_singular_vectors=False,tol=1e-7)[0]
    idx_i=(a+np.arange(L))%p; idx_j=(d*np.arange(L))%p
    Gc=np.conj(G)
    def mv(v):
        w=np.zeros(p); np.add.at(w,idx_j,np.real(v)); c=sf.irfft(sf.rfft(w)*G,n=p,workers=3)
        return c[idx_i]
    def rmv(u):
        z=np.zeros(p); np.add.at(z,idx_i,np.real(u)); e=sf.irfft(sf.rfft(z)*Gc,n=p,workers=3)
        return e[idx_j]
    op=LinearOperator((L,L),matvec=mv,rmatvec=rmv,dtype=np.float64)
    return svds(op,k=1,return_singular_vectors=False,tol=1e-6)[0]
