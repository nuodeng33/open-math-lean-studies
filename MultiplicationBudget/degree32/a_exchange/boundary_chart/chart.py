"""Moving-coordinate chart t=1/(b_native−S13/4) of the b-infinity K-zero branches."""
from pathlib import Path
from model import forms
from flint import fmpq_mpoly_ctx
import sys, json
here = Path(__file__).resolve().parent
from flint import fmpq_mpoly_ctx
def form():
    F,n=forms(True);ctx=F[0].context();X=list(ctx.gens());K,U,W,l,g,t=X[:6];weights=(2,1,1,1,3,-1);result=[];val=[]
    for f in F:
        data=f.to_dict();orders={m:sum(q*k for q,k in zip(m,weights)) for m in data};lo=min(orders.values());val.append(int(lo));ff=ctx.from_dict({(*m[:5],orders[m]-lo,*m[6:]):v for m,v in data.items()});result.append(ff)
    return result,n,val
