"""Exact mixed cells for the physical 2-adic heights of the angular equations."""
from collections import defaultdict,Counter
from pathlib import Path
from math import gcd
import csv,gzip
import numpy as np
from flint import fmpz_mat
from even_axis_native import build


def coefficients():
    R,F=build(None);x=list(R.gens())
    x[11]=F[6].subs({11:0});x[7]=F[7].compose(*x).subs({7:0})/2
    columns=[i for i in range(12) if i not in (7,11)]
    ps=[{tuple(int(k[i]) for i in columns):v for k,v in F[j].compose(*x).to_dict().items()}
        for j in (0,8,1,2,3,4,5,9,10,11)]
    A=[sorted(f) for f in ps]
    def v2(n):
        n=abs(int(n));return (n&-n).bit_length()-1
    H=[[v2(f[m].numerator)-v2(f[m].denominator) for m in row] for f,row in zip(ps,A)]
    return A,H


def active_faces():
    T,H=coefficients();T=[np.array(row,dtype=np.int64) for row in T]
    H=[np.array(a,dtype=np.int64) for a in H]
    n=len(T);hp={};groups=Counter();tie_signs=set();seen=set()
    with gzip.open(Path(__file__).with_name('even-axis-2adic-cells.csv.gz'),'rt',encoding='ascii') as raw:
        for row in csv.reader(raw):
            vol,*idx=map(int,row)
            edges=tuple(tuple(sorted(e)) for e in zip(idx[::2],idx[1::2]))
            assert edges not in seen
            seen.add(edges)
            mat=fmpz_mat([(a[l]-a[r]).tolist() for a,(l,r) in zip(T,edges)])
            assert vol>0 and abs(mat.det())==vol
            inv=mat.inv()*vol
            assert all(v.denominator==1 for v in inv.entries())
            adj=np.array(inv.tolist(),dtype=np.int64)
            diff=np.array([hh[r]-hh[l] for hh,(l,r) in zip(H,edges)],dtype=np.int64)
            assert int(abs(adj).max())*n*100<2**50
            w=adj@diff
            d=gcd(vol,*map(int,w));key=(vol//d,*[int(c)//d for c in w])
            groups[key]+=vol
            faces=[]
            for j,(a,h,(l,r)) in enumerate(zip(T,H,edges)):
                cost=a@w+h*vol
                lo=cost.min()
                active=np.flatnonzero(cost==lo)
                assert cost[l]==lo and cost[r]==lo
                faces.append(tuple(map(int,active)))
                for k in active:
                    if k==l or k==r:continue
                    # Coefficients of the infinitesimal perturbations are
                    # read by block, then by index inside a block.
                    lam=(a[k]-a[l])@adj
                    sign=0
                    for m,(l0,r0) in enumerate(edges):
                        entries={l0:-int(lam[m]),r0:int(lam[m])}
                        if m==j:
                            entries[l0]-=vol
                            entries[int(k)]=vol
                        nz=[v for k,v in sorted(entries.items()) if v]
                        if nz:
                            sign=1 if nz[0]>0 else -1
                            break
                    assert sign;tie_signs.add(sign)
            if key in hp:assert hp[key]==faces
            else:hp[key]=faces
    assert len(tie_signs)==1 and sum(groups.values())==13654
    return [[tuple(map(int,a)) for a in row] for row in T],hp,groups


if __name__=="__main__":
    T,hp,groups=active_faces()
    print(len(hp),sum(v for (d,*_),v in groups.items() if d%2==0))
