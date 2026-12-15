
import numpy as np, math, time
def leg(p):
    c=np.full(p,-1.0); c[0]=0; c[(np.arange(1,p,dtype=np.int64)**2)%p]=1; return c
def isprime(n):
    if n<2: return False
    for q in range(2,int(n**.5)+1):
        if n%q==0: return False
    return True
rng=np.random.default_rng(3)
print("== sup_theta |sum_{|h|<L} chi(c+h) e(h theta)| / sqrt p  (c=0: single AP; c random: cross block of common-step APs)")
for p0 in [10**4, 10**5, 10**6]:
    p=next(q for q in range(p0,p0+2000) if q%4==1 and isprime(q)); chi=leg(p)
    for a in [0.6,0.7]:
        L=int(p**a); h=np.arange(-(L-1),L)
        out=[]
        for c in [0]+[int(rng.integers(1,p)) for _ in range(4)]:
            coef=chi[(c+h)%p]; N=1<<int(math.ceil(math.log2(16*L)))
            arr=np.zeros(N); arr[:len(h)]=coef
            out.append(np.abs(np.fft.fft(arr)).max()/math.sqrt(p))
        print(p,"alpha",a,"L",L,"c=0: %.3f  random c: %s"%(out[0]," ".join("%.3f"%x for x in out[1:])))
print("== record least QNR among primes p = 1 mod 8 below 2e7")
t=time.time(); N=2*10**7
sieve=np.ones(N+1,bool); sieve[:2]=False
for q in range(2,int(N**.5)+1):
    if sieve[q]: sieve[q*q::q]=False
ps=np.nonzero(sieve)[0]; ps=ps[ps%8==1]
small=[q for q in range(3,60) if isprime(q)]
best=0; recs=[]
for p in ps.tolist():
    n=None
    for q in small:
        if pow(q,(p-1)//2,p)!=1: n=q; break
    if n is None: n=61
    if n>best: best=n; recs.append((p,n))
print(recs, "time %.0fs"%(time.time()-t))
