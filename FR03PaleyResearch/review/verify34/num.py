
import numpy as np, sys, time, json
from scipy.sparse.linalg import eigsh, LinearOperator
from sympy import isprime
def chi_table(p):
    c=np.full(p,-1,dtype=np.int8); c[0]=0
    sq=(np.arange(1,(p-1)//2+1,dtype=np.int64)**2)%p; c[sq]=1; return c
def sup_symbol(vals, L):
    # vals: t(k) for k=-(L-1)..L-1 ; sup_theta |sum t(k) e(k theta)| on fine grid
    n=len(vals); G=1
    while G<16*n: G*=2
    F=np.fft.fft(vals,G)   # |.| invariant under shift of k-index
    return np.abs(F).max()
def lam_union(ch,p,starts,L):
    idx=np.concatenate([ (s+np.arange(L))%p for s in starts]); idx=np.unique(idx)
    fch=np.fft.rfft(ch.astype(float))
    def mv(v):
        w=np.zeros(p); w[idx]=v.ravel()
        y=np.fft.irfft(np.fft.rfft(w)*fch,p)   # y[x]=sum_j chi(x-j) w_j
        return y[idx]
    op=LinearOperator((len(idx),len(idx)),matvec=mv,dtype=float)
    vals=eigsh(op,k=1,which='LM',tol=1e-6,return_eigenvectors=False)
    return abs(vals[0]), len(idx)
rng=np.random.default_rng(1)
p=int(sys.argv[1]); alpha=float(sys.argv[2]); ncs=int(sys.argv[3])
ch=chi_table(p); L=int(p**alpha); sp=np.sqrt(p)
ks=np.arange(-(L-1),L)
diag=sup_symbol(ch[ks%p].astype(float),L)/sp
cs=list(rng.integers(2*L,p-2*L,ncs))
best=(0,None)
for c in cs:
    s=sup_symbol(ch[(ks+c)%p].astype(float),L)/sp
    if s>best[0]: best=(s,int(c))
lam1,_=lam_union(ch,p,[0],L)
lam2,n2=lam_union(ch,p,[0,best[1]],L)
# n_p
n_p=next(x for x in range(2,p) if ch[x]==-1)
print(json.dumps(dict(p=p,n_p=n_p,alpha=alpha,L=L,sup_diag=round(diag,4),sup_cross_max=round(best[0],4),c=best[1],
  rho_single=round(lam1/sp,4),rho_union2=round(lam2/sp,4),PV_log=round(np.log(p),2))))
