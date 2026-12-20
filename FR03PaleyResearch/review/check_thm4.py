
import numpy as np, math
rng=np.random.default_rng(7)
def leg(p):
    c=np.full(p,-1,dtype=np.int64); c[0]=0; c[(np.arange(1,p)**2)%p]=1; return c
def isprime(n): return n>1 and all(n%q for q in range(2,int(n**.5)+1))
for p in [p for p in range(10001,10100) if p%4==1 and isprime(p)][:1]+[p for p in range(40001,40200) if p%4==1 and isprime(p)][:1]:
    chi=leg(p); sp=p**.5; W=1+2*sp*(1+math.log(p))
    for r,H in [(1,int(p**(9/16))),(2,int(p**0.5))]:
        d=1; starts=[0]+[int(rng.integers(p)) for _ in range(r-1)]
        S0=sorted(set((a+d*l)%p for a in starts for l in range(H)))
        S0a=np.array(S0); inS0=np.zeros(p,bool); inS0[S0a]=True
        cand=np.array([x for x in range(p) if not inS0[x]])
        rows=chi[(cand[:,None]-S0a[None,:])%p].astype(float)   # |cand| x |S0|
        for Tsize in [5,20,60]:
            # adversarial greedy: maximize cross-block norm
            v=rng.standard_normal(len(S0)); v/=np.linalg.norm(v); T=[]
            for it in range(Tsize):
                sc=np.abs(rows@v); sc[T]=-1; T.append(int(np.argmax(sc)))
                Mx=rows[T]; u,s,vt=np.linalg.svd(Mx,full_matrices=False); v=vt[0]
            Tx=cand[T]; S=np.concatenate([S0a,Tx])
            A=chi[(S[:,None]-S[None,:])%p].astype(float)
            nS=np.linalg.norm(A,2); n0=np.linalg.norm(A[:len(S0),:len(S0)],2); nT=np.linalg.norm(A[len(S0):,len(S0):],2)
            cr=np.linalg.norm(A[len(S0):,:len(S0)],2)
            # actual max correlation over pairs in T against each full progression
            mc=0
            for a in starts:
                P=np.array([(a+d*l)%p for l in range(H)])
                Rm=chi[(Tx[:,None]-P[None,:])%p].astype(float); Gm=Rm@Rm.T; np.fill_diagonal(Gm,0); mc=max(mc,abs(Gm).max())
            bound_cross=math.sqrt(r*(H+(Tsize-1)*W)); bound_cross_emp=math.sqrt(r*(H+(Tsize-1)*mc))
            ok = nS <= max(n0,nT)+cr+1e-9 and cr<=bound_cross+1e-9 and cr<=bound_cross_emp+1e-9
            thm_T=0.5/r*sp/(1+math.log(p))
            print(f"p={p} r={r} H={H} |T|={Tsize} (thm allows <{thm_T:.1f}) ||A_S||/sqrtp={nS/sp:.3f} ||A_S0||/sqrtp={n0/sp:.3f} cross/sqrtp={cr/sp:.3f} "
                  f"crossBound(W)/sqrtp={bound_cross/sp:.3f} crossBound(emp maxcorr={mc:.0f})/sqrtp={bound_cross_emp/sp:.3f} chain_ok={ok}")
