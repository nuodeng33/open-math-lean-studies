
import json, numpy as np, math, io, sys, contextlib
def fit(P,Y):
    P=np.log(np.array(P,float)); Y=np.log(np.array(Y,float)); b,a=np.polyfit(P,Y,1)
    r=Y-(a+b*P); se=math.sqrt(np.sum(r**2)/max(1,len(P)-2)/np.sum((P-P.mean())**2)); return b,se
o=[]
A=[json.loads(l) for l in open('data_structA.jsonl')]
o.append('## T1. Intervals [0,p^alpha), exact Toeplitz spectra, 60 primes 1e3..1e6 (Job A)\n')
o.append('| alpha | Paley slope dlogρ/dlogp (p≥1e4) | control slope | random-Toeplitz model slope -(1-α)/2 | Paley mean ρ, p≥3e5 | Paley max ρ, p≥3e5 |\n|---|---|---|---|---|---|')
iv=[r for r in A if r['fam']=='interval']
for a in [0.55,0.6,0.65,0.7,0.75,0.8]:
    row=[]
    for kn in ('paley','control'):
        xs=sorted((r['p'],max(r['rho_max'],r['rho_min'])) for r in iv if r['kern']==kn and r['alpha']==a)
        P=[x[0] for x in xs if x[0]>=1e4]; Y=[x[1] for x in xs if x[0]>=1e4]; b,se=fit(P,Y); row.append((b,se,[x[1] for x in xs if x[0]>=3e5]))
    o.append('| %.2f | %.3f ± %.3f | %.3f ± %.3f | %.3f | %.3f | %.3f |'%(a,row[0][0],row[0][1],row[1][0],row[1][1],-(1-a)/2,np.mean(row[0][2]),max(row[0][2])))
st=[r for r in A if r['fam']!='interval']
o.append('\n## T2. Structured families, best ρ over trials (Paley / control), Job A\n')
fams=['GAP2','GAP2_L2=2','GAP3','GAP4','bohr2','bohr8','cliqueNbhd','random']
for a in (0.55,0.6,0.65,0.7):
    ps=sorted(set(r['p'] for r in st if r['alpha']==a and r['p']>=1e4))
    o.append('\nalpha=%.2f\n\n| family | '%a+' | '.join(str(p) for p in ps)+' | slope (Paley, all-trial max) |\n|'+'---|'*(len(ps)+2))
    for f in fams:
        cells=[]; P=[];Y=[]
        for p in ps:
            v=[r['rho'] for r in st if r['fam']==f and r['p']==p and r['alpha']==a and r['kern']=='paley']
            w=[r['rho'] for r in st if r['fam']==f and r['p']==p and r['alpha']==a and r['kern']=='control']
            if v and w: cells.append('%.3f/%.3f'%(max(v),max(w))); P.append(p); Y.append(max(v))
            else: cells.append('-')
        b,se=fit(P,Y) if len(P)>2 else (float('nan'),0)
        o.append('| %s | '%f+' | '.join(cells)+' | %.3f ± %.3f |'%(b,se))
C2=[json.loads(l) for l in open('data_biasedC_lowalpha.jsonl')]
o.append('\n## T3. Intervals at biased primes (large least non-residue n_p) vs the next ordinary prime (Jobs C, C2)\n')
o.append('| p | n_p | ρ(I) α=0.50 | 0.52 | 0.55 | 0.60 | next prime p\' | n_p\' | ρ α=0.50 | 0.55 | 0.60 |\n|---|---|---|---|---|---|---|---|---|---|---|')
for i in range(0,len(C2)-1,2):
    b,c=C2[i],C2[i+1]
    o.append('| %d | %d | %.3f | %.3f | %.3f | %.3f | %d | %d | %.3f | %.3f | %.3f |'%(b['p'],b['nonres'],b['int0.50'],b['int0.52'],b['int0.55'],b['int0.60'],c['p'],c['nonres'],c['int0.50'],c['int0.55'],c['int0.60']))
bb=[d for d in C2 if d['tag']=='biased' and d['p']>=3e4]
for a in ('0.50','0.52','0.55','0.60'):
    b,se=fit([d['p'] for d in bb],[d['int'+a] for d in bb]); o.append('\nbiased-prime slope α=%s: %.3f ± %.3f (n=%d, p ∈ [3e4, %d])'%(a,b,se,len(bb),max(d['p'] for d in bb)))
C=sorted([json.loads(l) for l in open('data_biasedC.jsonl')],key=lambda d:d['p'])
o.append('\n\nJob C (α=0.65, 0.70, flat GAP2 {x+bm: x<H/2, b∈{0,1}}, best of 4 m, α=0.6):\n\n| p | n_p | ρ(I) 0.65 | ρ(I) 0.70 | Fejér (const. vector) 0.55 | ρ(I) 0.55 | flat GAP2 0.60 |\n|---|---|---|---|---|---|---|')
for d in C: o.append('| %d | %d | %.3f | %.3f | %.3f | %.3f | %s |'%(d['p'],d['nonres'],d['int0.65'],d['int0.70'],d['fej0.55'],d['int0.55'],('%.3f'%d['gap2f0.60']) if 'gap2f0.60' in d else '-'))
B=[json.loads(l) for l in open('data_searchB.jsonl')]
o.append('\n## T4. FFT-guided swap local search (Job B), best of 3 seeds, time-limited (loose lower bounds)\n\n| α | p | k | Paley best ρ (seed) | control best ρ | heuristic 2√(k log(p/k)/p) |\n|---|---|---|---|---|---|')
for p in sorted(set(r['p'] for r in B)):
    for a in ['c2',0.55,0.6,0.65,0.7]:
        rp=[r for r in B if r['alpha']==a and r['p']==p and r['kern']=='paley']; rc=[r['rho'] for r in B if r['alpha']==a and r['p']==p and r['kern']=='control']
        if not rp: continue
        k=rp[0]['k']; bp=max(rp,key=lambda r:r['rho'])
        o.append('| %s | %d | %d | %.3f (%s, n=%d) | %s | %.3f |'%(a,p,k,bp['rho'],bp['seed'],len(rp),('%.3f'%max(rc)) if rc else '-',2*math.sqrt(k*math.log(p/k)/p)))
D=[json.loads(l) for l in open('data_biasedD.jsonl')]
o.append('\n## T5. Local search at biased vs ordinary primes (Job D)\n\n| p | tag | α | k | seed | ρ start → ρ end |\n|---|---|---|---|---|---|')
for r in sorted(D,key=lambda r:(r['p'],r['alpha'],r['seed'])): o.append('| %d | %s | %.2f | %d | %s | %.3f → %.3f |'%(r['p'],r['tag'],r['alpha'],r['k'],r['seed'],r['rho0'],r['rho']))
open('REPORT_tables.md','w').write('\n'.join(o)+'\n')
print('\n'.join(o)[:9000])
