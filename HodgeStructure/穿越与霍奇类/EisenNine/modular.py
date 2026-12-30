"""Second calculation: unscaled series, positive root, one negative leaf."""
from pathlib import Path
from math import factorial
from fractions import Fraction as F
import numpy as np
import json
from volume import weights
if not __debug__:raise SystemExit("Run without -O")

def evaluate(t,p):
    h=16
    mod=lambda x:x.numerator*pow(x.denominator,-1,p)%p
    fact=[factorial(j)%p for j in range(2*h+1)]
    inv=[0]+[pow(j,-1,p)for j in range(1,2*h+1)]
    ff=[pow(a,-1,p)for a in fact]
    phase=t['phase']
    ids=[[i for i,v in enumerate(phase)if v==a] for a in range(3)]
    li={x:i for l in ids for i,x in enumerate(l)}
    wt=[[mod(weights(t['spectra'][i])/2)for i in l]for l in ids]
    powers=[np.array([[pow(x,k,p)for x in l]for k in range(2*h+2)],dtype=np.int64)for l in wt]
    mats=[[np.zeros((len(a),len(b),len(ids[(u+v)%3])),dtype=np.int64)
           for v,b in enumerate(ids)]for u,a in enumerate(ids)]
    for i,j,k,r in t['mult']:
        mats[phase[i]][phase[j]][li[i],li[j],li[k]]=r%p
    L={};G={}
    for k in range(1,h+1):
        for b in (0,1):
            if k-b>h-1:continue
            a=(k+b)%3
            w=powers[a]
            size=len(ids[a])
            if k==1:
                vec=np.array([int(i in t['B' if b else 'R']) for i in ids[a]],dtype=np.int64)
                for u in range(h-1):
                    dvec=vec*w[u]%p*(ff[u]*ff[u]%p)%p
                    L[k,b,u]=G[k,b,1,u]=dvec
                continue
            for l in range(2,k+1):
                for u in range(h-k+l-1):
                    out=np.zeros(size,dtype=np.int64)
                    for j in range(1,k-l+2):
                        for e in range(b+1):
                            for v in range(u+1):
                                left=L.get((j,e,v))
                                right=G.get((k-j,b-e,l-1,u-v))
                                if left is None or right is None:continue
                                block=mats[(j+e)%3][(k-j+b-e)%3]
                                outer=(left[:,None]*right[None,:]%p).ravel()
                                out+=outer@block.reshape(len(outer),-1)
                    G[k,b,l,u]=out%p*inv[l]%p
            T=[sum(G[k,b,l,l-2-u]*fact[l-2]for l in range(u+2,k+1))%p*ff[u]%p
               for u in range(k-1)]
            if k==h:
                r=sum(w[u]*T[u]%p*ff[u]for u in range(k-1))%p
                value=sum(t['sizes'][i]*int(r[li[t['inverse'][i]]])for i in t['R'])
                return value*fact[h-2]*fact[h-1]*pow(t['order'],-1,p)%p
            for u in range(h-k):
                v=sum(w[r+u+1]*T[r]%p*(inv[r+u+1]*ff[r]*ff[u]**2%p)for r in range(k-1))
                L[k,b,u]=G[k,b,1,u]=(-v)%p

def checks():
    data=json.loads(Path("classes.json").read_bytes())
    expected=[F(474322390816092832927,306110016),F(46209226597188806701,4251528),
              F(763608964097832149,354294),F(3052275421994622919,472392),
              F(4320868793411354,177147),F(2160434396705677,59049)]
    for p in (65537,65497):
        red=lambda x:x.numerator*pow(x.denominator,-1,p)%p
        s=0
        for t,q in zip(data,expected):
            v=evaluate(t,p)
            print("prime",p,"roots",t["roots"],"positive root",v,"expected",red(q),flush=True)
            assert v==red(q)
            s+=red(F(t["mu"]*t["orbit"]*t["order"],155520))*v
        print("projected",s%p,flush=True)
        assert s%p==red(F(4965040205125,729))
if __name__=="__main__":checks()
