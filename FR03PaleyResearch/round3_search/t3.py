
import json, numpy as np
from lib3 import *
R=[json.loads(l) for l in open('data_searchB.jsonl')]
for r in R:
    if r['kern']!='paley' or r['p']!=200017 or r['alpha'] not in (0.6,0.65): continue
    p=r['p']; S=np.array(r['S']); k=len(S)
    ind=np.zeros(p); ind[S]=1; F=np.abs(np.fft.fft(ind)); F[0]=0
    top=np.argsort(-F)[:5]
    c=legendre(p); K=Kernel(c); lam,v=K.top(S)
    u=np.zeros(p); u[S]=v; vh=np.abs(np.fft.fft(u))**2; vh[0]=0
    # fraction of |v^|^2 mass on residues, and concentration of v^ mass on top frequencies
    massQ=vh[c==1].sum()/vh.sum(); srt=np.sort(vh)[::-1]; cum=np.cumsum(srt)/srt.sum()
    print(r['alpha'],r['seed'],'rho %.3f'%r['rho'],'top |1_S^| /k:',[(int(t),round(F[t]/k,3)) for t in top],
          'massQ %.3f'%massQ, '#freq for 50%% mass: %d, 90%%: %d'%(np.searchsorted(cum,.5)+1,np.searchsorted(cum,.9)+1))
