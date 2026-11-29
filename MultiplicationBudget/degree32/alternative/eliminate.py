"""Build a triangularly reduced fibre over an odd finite field (python-flint)."""
import argparse
from random import Random
from flint import nmod_mpoly_ctx
from normalize import CHARTS, shape, weights


def inverse_series_chart(chart, par, cap, target):
    ds,stages=CHARTS[chart]
    def blank():
        return [0]*(cap+1)
    def addtimes(left,right,shift,c):
        for j in range(cap+1-shift):
            if right[j]:
                left[j+shift]+=c*right[j]
    def prod(a,b):
        out=blank()
        for i,c in enumerate(a):
            if c:
                addtimes(out,b,i,c)
        return out
    unit=blank()
    unit[0]=1
    ps=[unit,unit,unit]
    q4=unit[:]
    if cap>=1:
        q4[1]=par[0]
    ps.append(q4)
    q8=prod(q4,q4)
    for deficit,c in [(2,par[1]),(3,par[2]+par[0]*par[1]),(5,par[3])]:
        if deficit<=cap:
            q8[deficit]+=c
    ps.append(q8)
    idx=4
    for pair in stages:
        ff=[]
        for h in pair:
            q=ps[h][:]
            for j in range(1,h):
                addtimes(q,ps[j],ds[h]-ds[j],par[idx])
                idx+=1
            ff.append(q)
        ps.append(prod(*ff))
    result=[c-v for c,v in zip(ps[-1],target)]
    for d,p in reversed(list(zip(ds[:-1],ps[:-1]))):
        r=32-d
        if r<=cap:
            addtimes(result,p,r,-result[r])
    return result[-1]


def equations_for(chart,prime,seed,center):
    w,o=weights(chart)
    # Weights force each equation to be affine in its fresh coordinate(s).
    # Its constant leading multiplier is read off on the corresponding axis.
    pivots={}
    for j,deg in enumerate(w):
        if deg in o:
            derivative=shape(chart,[int(i==j) for i in range(25)])[o.index(deg)]%prime
            if derivative:
                pivots[deg]=(j,derivative)
    free=[j for j in range(25) if j not in {i for i,_ in pivots.values()}]
    free.sort(key=lambda i:-w[i])
    names=[f"x{j}" for j in free]
    ctx=nmod_mpoly_ctx.get(names,prime)
    pars=[ctx.constant(0) for j in range(25)]
    for j,var in zip(free,ctx.gens()):
        pars[j]=var
    rng=Random(seed)
    target=[1]+[rng.randrange(prime) for _ in range(32)]
    if center:
        target[1]=0
    equations=[]
    for deg in o:
        r=inverse_series_chart(chart,pars,deg,target)
        if deg in pivots:
            j,c=pivots[deg]
            pars[j]=-r*pow(c,-1,prime)
        else:
            equations.append(r)
    return names,free,equations


def make(chart,prime,seed,destination,center=False):
    names,free,equations=equations_for(chart,prime,seed,center)
    print("vars",len(free),"equations",len(equations),"total degrees",
          [f.total_degree() for f in equations],"terms",[len(f) for f in equations])
    with open(destination,"w",encoding="ascii",newline="\n") as stream:
        stream.write(",".join(names)+"\n"+str(prime)+"\n")
        stream.write(",\n".join(str(f).replace(" ","") for f in equations)+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--chart",choices=CHARTS,default="20x12")
    cli.add_argument("--p",type=int,default=101)
    cli.add_argument("--seed",type=int,default=232)
    cli.add_argument("--out",required=True)
    cli.add_argument("--center",action="store_true")
    a=cli.parse_args()
    make(a.chart,a.p,a.seed,a.out,a.center)
