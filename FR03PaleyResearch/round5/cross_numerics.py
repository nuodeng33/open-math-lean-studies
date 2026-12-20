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
        w=np.zeros(p); np.add.at(w,idx_j,np.real(v)); c=sf.irfft(sf.rfft(w)*G,n=p,workers=8)
        return c[idx_i]
    def rmv(u):
        z=np.zeros(p); np.add.at(z,idx_i,np.real(u)); e=sf.irfft(sf.rfft(z)*Gc,n=p,workers=8)
        return e[idx_j]
    op=LinearOperator((L,L),matvec=mv,rmatvec=rmv,dtype=np.float64)
    return svds(op,k=1,return_singular_vectors=False,tol=1e-6)[0]
mode=sys.argv[1]
out=open(f"cross_{mode}.jsonl","a")
if mode=="trend":
    for p in [100049,300017,1000033,87481,515761]:
        assert p%4==1
        g=legendre_table(p); G=sf.rfft(g)
        ds=[int(x) for x in rng.integers(2,p-1,size=6)]
        named={2:"d=2",p-1:"d=-1",(p+1)//2:"d=1/2",1:"d=1"}
        for al in [0.55,0.6,0.7]:
            L=int(round(p**al))
            for d in list(named)+ds:
                for a in [0,int(rng.integers(0,p))]:
                    t=time.time(); s=norm_cross(g,G,p,L,a,d)
                    rec=dict(p=p,alpha=al,L=L,d=d,H=height(d,p),a=a,rho=s/math.sqrt(p),rm=2*math.sqrt(L/p),m4=(2*L**3)**0.25/math.sqrt(p),sec=round(time.time()-t,2),tag=named.get(d,"rand"))
                    out.write(json.dumps(rec)+"\n"); out.flush(); print(rec,flush=True)
elif mode=="scan":
    # all d (and 3 shifts a) at small p: look for exceptional steps
    for p,al,na in [(10009,0.6,3),(40009,0.6,1)]:
        g=legendre_table(p); G=sf.rfft(g); L=int(round(p**al))
        dl = range(1,p) if p<20000 else [int(x) for x in rng.choice(np.arange(1,p),size=4000,replace=False)]
        as_=[0]+[int(x) for x in rng.integers(0,p,size=na-1)]
        res=[]
        for d in dl:
            for a in as_:
                res.append((norm_cross(g,G,p,L,a,d)/math.sqrt(p),d,a))
        res.sort(reverse=True); vals=np.array([r[0] for r in res])
        rec=dict(p=p,alpha=al,L=L,n=len(res),mean=float(vals.mean()),median=float(np.median(vals)),q99=float(np.quantile(vals,0.99)),
                 max=float(vals.max()),top=[(round(r[0],4),r[1],height(r[1],p),r[2]) for r in res[:15]],
                 m4_bound=(2*L**3)**0.25/math.sqrt(p),rm=2*math.sqrt(L/p))
        out.write(json.dumps(rec)+"\n"); out.flush(); print(rec,flush=True)
