
import numpy as np, math
def leg(p):
    c=np.full(p,-1.0); c[0]=0; c[(np.arange(1,p)**2)%p]=1; return c
def omega(H):
    n=np.arange(-H,2*H)
    om=np.array([max(0,min(2*H-1,k+H)-max(0,k)+1) for k in n])/H
    return n,om
def Wstar(p,H): return 2*(H+1)/p+4*math.sqrt(2)*math.sqrt(p)*math.sqrt((H+1)/H)+8*(H+1)/math.sqrt(p)
print("== L1 Fourier mass of the majorant vs claimed bound")
for p in [1009,10009,100049]:
    for H in [1,2,10,int(p**0.5),int(p**(9/16)),p//3]:
        n,om=omega(H); w=np.zeros(p); w[n%p]=om
        assert abs(w.sum()-2*(H+1))<1e-6 and w[:H].min()>=1-1e-12
        wh=np.fft.fft(w); L1=np.abs(wh[1:]).sum()
        bd=2*p*math.sqrt(2*(H+1)/H)+4*(H+1)
        print(p,H,"sum_{t!=0}|w^|=%.0f bound=%.0f ratio=%.3f"%(L1,bd,L1/bd))
print("== exhaustive max correlation over ALL pairs x!=x' (a=0,d=1 WLOG)")
for p,Hs in [(1009,[int(1009**(9/16)),336]),(4001,[int(4001**(9/16)),1333]),(10009,[int(10009**(9/16))])]:
    chi=leg(p); m=np.arange(p)
    for H in Hs:
        n,om=omega(H); w=np.zeros(p); w[n%p]=om
        Wf=np.fft.fft(w[::-1].copy())  # for correlation
        best=0
        for g in range(1,p):
            G=chi[(m*((m+g)%p))%p]   # chi(m(m+g))
            # C(x) = sum_n w(n) G(x-n) = (w * G)(x)
            C=np.real(np.fft.ifft(np.fft.fft(w)*np.fft.fft(G)))
            best=max(best,np.abs(C).max())
        print(p,H,"exact max=%.1f  W*=%.1f  ratio=%.3f  max/sqrt(p)=%.2f"%(best,Wstar(p,H),best/Wstar(p,H),best/math.sqrt(p)))
