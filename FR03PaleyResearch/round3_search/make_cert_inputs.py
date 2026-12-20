
import json, numpy as np
rows=[]
for p in (87481, 515761, 1672609):
    for a in (0.5, 0.55):
        k=int(round(p**a)); rows.append(dict(p=p,alpha=a,kern='paley',seed='interval',rho=0,S=list(range(k))))
B=[json.loads(l) for l in open('data_searchB.jsonl')]
b=max([r for r in B if r['kern']=='paley' and r['p']==200017 and r['alpha']==0.6],key=lambda r:r['rho']); rows.append(b)
with open('cert_inputs.jsonl','w') as f:
    for r in rows: f.write(json.dumps(r)+'\n')
