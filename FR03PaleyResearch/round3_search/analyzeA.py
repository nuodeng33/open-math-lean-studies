
import json, numpy as np, collections, sys
R=[json.loads(l) for l in open('data_structA.jsonl')]
# intervals
iv=[r for r in R if r['fam']=='interval']
print('INTERVALS: rho=max(rho_max,rho_min); fit log rho = a + b log p over p>=1e4 (paley | control)')
for a in [0.55,0.6,0.65,0.7,0.75,0.8]:
    line=[]
    for kn in ['paley','control']:
        xs=[(r['p'],max(r['rho_max'],r['rho_min'])) for r in iv if r['kern']==kn and r['alpha']==a]
        xs.sort(); P=np.array([x[0] for x in xs]); Y=np.array([x[1] for x in xs])
        m=P>=1e4; b,a0=np.polyfit(np.log(P[m]),np.log(Y[m]),1)
        res=np.log(Y[m])-(a0+b*np.log(P[m])); se=np.sqrt(np.sum(res**2)/(m.sum()-2)/np.sum((np.log(P[m])-np.log(P[m]).mean())**2))
        top=Y[P>=3e5]
        line.append('%s slope %.3f±%.3f (rand-Toeplitz pred %.3f) mean rho[p>=3e5]=%.3f max=%.3f'%(kn,b,se,-(1-a)/2,top.mean(),top.max()))
    print(a,' | '.join(line))
st=[r for r in R if r['fam']!='interval']
fams=sorted(set(r['fam'] for r in st))
ps=sorted(set(r['p'] for r in st))
for a in [0.55,0.6,0.65,0.7]:
    print('\nalpha',a,' best rho per family (paley/control) by p')
    print('fam'.ljust(12),' '.join(str(p).rjust(13) for p in ps))
    for f in fams:
        row=[]
        for p in ps:
            v=[r['rho'] for r in st if r['fam']==f and r['p']==p and r['alpha']==a and r['kern']=='paley']
            w=[r['rho'] for r in st if r['fam']==f and r['p']==p and r['alpha']==a and r['kern']=='control']
            row.append(('%.3f/%.3f'%(max(v),max(w)) if v and w else '-').rjust(13))
        print(f.ljust(12),' '.join(row))
