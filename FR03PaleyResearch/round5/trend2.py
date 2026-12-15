# Reduced trend runs (a=0 and one random a only for small L) to finish within the time budget.
import sys, json, math, time, numpy as np, scipy.fft as sf
from cross_numerics_lib import legendre_table, height, norm_cross
rng=np.random.default_rng(int(sys.argv[1]))
jobs=json.loads(sys.argv[2])   # list of [p, alpha, nrand]
out=open("cross_trend.jsonl","a")
for p,al,nr in jobs:
    g=legendre_table(p); G=sf.rfft(g); L=int(round(p**al))
    named={1:"d=1",2:"d=2",p-1:"d=-1",(p+1)//2:"d=1/2"}
    ds=list(named)+[int(x) for x in rng.integers(2,p-1,size=nr)]
    for d in ds:
        t=time.time(); s=norm_cross(g,G,p,L,0,d)
        rec=dict(p=p,alpha=al,L=L,d=d,H=height(d,p),a=0,rho=s/math.sqrt(p),rm=2*math.sqrt(L/p),m4=(2*L**3)**0.25/math.sqrt(p),sec=round(time.time()-t,2),tag=named.get(d,"rand"))
        out.write(json.dumps(rec)+"\n"); out.flush(); print(rec,flush=True)
