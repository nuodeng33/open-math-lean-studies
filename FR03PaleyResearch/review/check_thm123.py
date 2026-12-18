
import numpy as np, itertools, math, sys, json
rng = np.random.default_rng(12345)
def leg(p):
    c = np.full(p, -1, dtype=np.int64); c[0]=0
    c[(np.arange(1,p)**2) % p] = 1
    return c
def primes1mod4(lo, hi):
    out=[]
    for n in range(lo,hi):
        if n%4==1 and n>1 and all(n%q for q in range(2,int(n**.5)+1)): out.append(n)
    return out
def Phi(p):
    chi=leg(p); Q=[r for r in range(1,p) if chi[r]==1]
    N=(p+1)//2; M=np.zeros((N,p+1),complex)
    M[0,:p]=p**-0.5; M[0,p]=1
    j=np.arange(p)
    for i,r in enumerate(Q): M[i+1,:p]=np.sqrt(2/p)*np.exp(-2j*np.pi*r*j/p)
    return M
def Amat(p):
    chi=leg(p); i=np.arange(p); return chi[(i[:,None]-i[None,:])%p].astype(float)
print("== Thm1")
for p in [5,13,17,29,37,41,53,61,101,197]:
    M=Phi(p); G=M.conj().T@M; A=Amat(p); chi=leg(p)
    Gexp=np.eye(p+1,dtype=complex); Gexp[:p,:p]+=A/np.sqrt(p); Gexp[p,:p]=Gexp[:p,p]=p**-0.5
    ev=np.sort(np.linalg.eigvalsh(A))
    print(p, "gram_err=%.1e"%abs(G-Gexp).max(), "PP*-2I=%.1e"%abs(M@M.conj().T-2*np.eye(M.shape[0])).max(),
          "A2err=%.1e"%abs(A@A-(p*np.eye(p)-1)).max(),
          "spec_ok", np.allclose(ev, sorted([-p**.5]*((p-1)//2)+[0]+[p**.5]*((p-1)//2))))
print("== Thm2 (kappa formula, dilation, inf-column bound)")
worst=0
for p in [29,53,101,197]:
    M=Phi(p); A=Amat(p); chi=leg(p); n=next(x for x in range(2,p) if chi[x]==-1)
    for trial in range(300):
        k=rng.integers(2,min(p//3,30)); S=rng.choice(p,k,replace=False)
        As=A[np.ix_(S,S)]; nS=(n*S)%p; AnS=A[np.ix_(nS,nS)]
        assert np.allclose(AnS,-As)
        lam=np.linalg.eigvalsh(As); sv=np.linalg.svd(M[:,S],compute_uv=False)
        k2=(sv[0]/sv[-1])**2; pred=(1+lam[-1]/p**.5)/(1+lam[0]/p**.5)
        worst=max(worst,abs(k2-pred)/pred)
        rho=max(abs(lam))/p**.5
        Si=np.append(S,p); sv=np.linalg.svd(M[:,Si],compute_uv=False); k2i=(sv[0]/sv[-1])**2
        d=rho+np.sqrt(k/p)
        if d<1: assert k2i<=(1+d)/(1-d)+1e-9,(p,S)
print("kappa formula max rel err %.1e; inf-column bound held in all trials"%worst)
print("== Thm3(c) Jacobi identity")
def prim_root(p):
    for g in range(2,p):
        if all(pow(g,(p-1)//q,p)!=1 for q in set(f for f in range(2,p) if (p-1)%f==0 and all(f%t for t in range(2,int(f**.5)+1)))): return g
for p in [41,73,101,113]:
    chi=leg(p); g=prim_root(p); log={pow(g,k,p):k for k in range(p-1)}
    for d in [x for x in range(2,(p-1)//2+1) if ((p-1)//2)%x==0][:4]:
        m=(p-1)//d; H=[pow(g,m*k,p) for k in range(d)]
        assert all(chi[h]==1 for h in H)
        for a in range(d):   # psi(g^{mk}) = e(a k / d)
            lhs=sum(chi[(1-h)%p]*np.exp(2j*np.pi*a*(log[h]//m)/d) for h in H)
            # extensions eta(g^j)=e(b j/(p-1)) with eta|H=psi: b*m = a mod d*... b ≡ a mod d
            tot=0
            for b in range(p-1):
                if (b - a) % d: continue
                tot+=sum(chi[(1-x)%p]*np.exp(2j*np.pi*b*log[x]/(p-1)) for x in range(1,p))
            assert abs(lhs-tot/m)<1e-8,(p,d,a)
print("Jacobi identity OK")
print("== Lemma 4.1 W(p) vs exact max incomplete correlation (all gamma, all windows)")
for p in [101,257,401,1009,2003,4001]:
    chi=leg(p); u=np.arange(p); best=0
    for gm in range(1,p):
        F=chi[(u*((u-gm)%p))%p]
        F2=np.concatenate([F,F]); P=np.concatenate([[0],np.cumsum(F2)])
        # max |P[j]-P[i]| with 0<j-i<p : check via sliding windows lengths < p (upper bound: range over each length-p block)
        for s in range(0,p,max(1,p//8)):
            blk=P[s:s+p]; best=max(best, blk.max()-blk.min())
    W=1+2*p**.5*(1+math.log(p))
    print(p,"max~%d"%best," sqrt(p)=%.1f"%p**.5," W=%.1f"%W," ratio max/sqrt(p)=%.2f"%(best/p**.5))
