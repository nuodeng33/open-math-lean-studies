
import json, numpy as np, math
def fit(P,Y):
    P=np.log(np.array(P,float)); Y=np.log(np.array(Y,float)); b,a=np.polyfit(P,Y,1)
    r=Y-(a+b*P); se=math.sqrt(np.sum(r**2)/max(1,len(P)-2)/np.sum((P-P.mean())**2)); return b,se,a
print('=== Job C: biased primes (least non-residue n_p large), interval rho at size p^alpha ===')
C=sorted([json.loads(l) for l in open('data_biasedC.jsonl')],key=lambda d:d['p'])
print('p n_p '+' '.join('int%.2f'%a for a in (0.55,0.6,0.65,0.7))+'  gap2f0.60')
for d in C: print(d['p'],d['nonres'],' '.join('%.3f'%d['int%.2f'%a] for a in (0.55,0.6,0.65,0.7)), '%.3f'%d.get('gap2f0.60',float('nan')))
for a in (0.55,0.6,0.65,0.7):
    P=[d['p'] for d in C if d['p']>=3e4]; Y=[d['int%.2f'%a] for d in C if d['p']>=3e4]
    b,se,a0=fit(P,Y); print('alpha',a,'slope d log rho/d log p = %.3f ± %.3f over %d biased primes in [3e4,%d]'%(b,se,len(P),max(P)))
print('\n=== Job B: local search best rho (paley / control), random-matrix heuristic 2 sqrt(k log(p/k)/p) ===')
B=[json.loads(l) for l in open('data_searchB.jsonl')]
for a in ['c2',0.55,0.6,0.65,0.7]:
    ps=sorted(set(r['p'] for r in B if r['alpha']==a))
    for p in ps:
        rp=[r for r in B if r['alpha']==a and r['p']==p and r['kern']=='paley']; rc=[r for r in B if r['alpha']==a and r['p']==p and r['kern']=='control']
        if not rp: continue
        k=rp[0]['k']; bp=max(rp,key=lambda r:r['rho']); bc=max([r['rho'] for r in rc]) if rc else float('nan')
        print(a,p,k,'paley %.3f (%s)'%(bp['rho'],bp['seed']),'control %.3f'%bc,'heur %.3f'%(2*math.sqrt(k*math.log(p/k)/p)))
