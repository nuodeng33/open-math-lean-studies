"""Universal (characteristic-zero) supports of the 12 residual equations.

The Newton supports include the target coefficients as algebraically
independent symbols before projecting out their exponents. This avoids
shrinking supports through cancellation at a finite-field sample.
"""
import argparse
from itertools import combinations,product
from pathlib import Path
from time import perf_counter
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"alternative"))
from flint import fmpq_mpoly_ctx
from normalize import weights,shape
from eliminate import inverse_series_chart


def system(chart,pivot=-1):
    wt,out=weights(chart)
    choices={}
    for j,power in enumerate(wt):
        if power in out:
            v=shape(chart,[int(k==j) for k in range(25)])[out.index(power)]
            if v:choices.setdefault(power,[]).append((j,v))
    piv={}
    for weight,opts in sorted(choices.items()):
        if pivot<0:piv[weight]=opts[-1]
        else:
            pivot,j=divmod(pivot,len(opts))
            piv[weight]=opts[j]
    if pivot>0:raise ValueError("Mixed-radix pivot number outside range")
    free=[j for j in range(25) if j not in {k for k,_ in piv.values()}]
    caps=[f"p{j}" for j in free]+[f"t{i}" for i in range(2,30)]
    ctx=fmpq_mpoly_ctx.get(caps)
    points=ctx.gens()
    p=[ctx.constant(0) for _ in range(25)]
    for j,t in zip(free,points):p[j]=t
    target=[ctx.constant(1),ctx.constant(0)]+list(points[len(free):])+[ctx.constant(0)]*3
    equations={}
    for d in out:
        v=inverse_series_chart(chart,p,d,target)
        if d in piv:
            j,c=piv[d]
            p[j]=-v/c
        else:
            equations[d]={tuple(mon[:len(free)]) for mon in v.to_dict()}
    return free,equations


def reduced(support):
    """Discard only exact midpoints; deleting original nonvertices is safe."""
    m=len(next(iter(support)))
    keep=set()
    for x in support:
        pos=[i for i in range(m) if x[i]>0]
        nonvertex=False
        for width in (1,2,3):
            for idx in combinations(pos,width):
                for signs in product((-1,1),repeat=width-1):
                    a,b=list(x),list(x)
                    for k,v in zip(idx,(1,*signs)):
                        a[k]+=v
                        b[k]-=v
                    if tuple(a) in support and tuple(b) in support:
                        nonvertex=True;break
                if nonvertex:break
            if nonvertex:break
        if not nonvertex:keep.add(x)
    return sorted(keep)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("chart",choices=("20x12","24x8","16x16_12x4"))
    p.add_argument("output",type=Path)
    p.add_argument("--pivot",type=int,default=-1,
                   help="mixed-radix index of constant triangular pivots, ordered by weight")
    args=p.parse_args()
    start=perf_counter()
    free,eq=system(args.chart,args.pivot)
    print("free coordinates",free,"weights",list(eq),flush=True)
    blocks=[]
    for d,s in eq.items():
        verts=reduced(s)
        print(f"{d}: {len(s)} universal monomials, {len(verts)} pass exact midpoint pruning",flush=True)
        blocks.append("{"+",".join("("+",".join(map(str,h))+")" for h in verts)+"}")
    args.output.write_text("{"+",\n".join(blocks)+"}\n",encoding="ascii")
    print("elapsed",round(perf_counter()-start,2),"seconds")
