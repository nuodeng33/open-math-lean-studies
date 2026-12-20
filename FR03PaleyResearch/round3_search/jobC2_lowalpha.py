
import json, numpy as np
from lib3 import *
from jobC_biased import least_nonres
C=sorted([json.loads(l) for l in open('data_biasedC.jsonl')],key=lambda d:d['p'])
smallp=[q for q in range(2,200) if is_prime(q)]
out=open('data_biasedC_lowalpha.jsonl','w')
# biased primes plus, for contrast, the nearest ordinary p=1 mod 4 above each
for d in C:
    for p,tag in ((d['p'],'biased'),(prime_1mod4_at_least(d['p']+100),'ordinary')):
        c=legendre(p); r=dict(p=p,tag=tag,nonres=least_nonres(p,smallp))
        for a in (0.5,0.52,0.55,0.6):
            H=int(round(p**a)); lm,ln=toeplitz_extremes(c,H); r['int%.2f'%a]=max(lm,-ln)/p**.5
        out.write(json.dumps(r)+'\n'); out.flush()
        print(r,flush=True)
