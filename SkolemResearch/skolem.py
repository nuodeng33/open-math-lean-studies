"""Exact rational preprocessing and one-sided certificates for bounded Continuous Skolem.

Input JSON: {"A": [[...]], "u": [...], "v": [...], "interval": [lo,hi]}.
Entries must be integers or strings accepted by fractions.Fraction.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
import json


def rational(x):
    if isinstance(x, bool) or not isinstance(x, (int, str, F)):
        raise ValueError("Use JSON integers or strings for exact rational data.")
    return F(x)


def parse(raw):
    a = [list(map(rational, row)) for row in raw["A"]]
    u, v = (list(map(rational, raw[name])) for name in ("u", "v"))
    lo, hi = map(rational, raw["interval"])
    n = len(a)
    if not n or any(len(row) != n for row in a) or len(u) != n or len(v) != n:
        raise ValueError("A must be a nonempty square matrix; u and v must match its dimension.")
    if lo < 0:
        raise ValueError("The time interval must start at a nonnegative rational.")
    return a, u, v, lo, hi


def dot(x,y):
    return sum((a*b for a,b in zip(x,y)), F(0))


def action(a, v):
    return [dot(row,v) for row in a]


def pair(x,y):
    return [a*b for a in x for b in y]


def transform(a,u,v,lo,hi):
    if hi < lo:
        return {"decision":"no", "reason":"empty interval"}
    n=len(a)
    rows=[u]
    at=list(zip(*a))
    for _ in range(n-1):
        rows.append(action(at, rows[-1]))
    moments=[dot(row,v) for row in rows]
    if all(m==0 for m in moments):
        return {"decision":"yes", "reason":"identically zero by Cayley-Hamilton", "moments":moments}
    if n==1:
        return {"decision":"no", "reason":"nonzero, dimension one"}
    ix=list(product(range(n), repeat=2))
    b=[[a[i][j]*(k==l)+(i==j)*a[k][l] for j,l in ix] for i,k in ix]
    out=[]
    weights=[F(0)]*(n*n)
    for r,row in enumerate(rows[:-1],start=1):
        weights=[p+q for p,q in zip(weights,pair(row,row))]
        out.append({"r":r,"u":weights})
    return {"decision":"requires-oracle","criterion":"some query has a zero with zero first and positive second derivative",
            "interval":[lo,hi],"dimension":n*n,"moments":moments,"A":b,"v":pair(v,v),"queries":out}


def bounds_at(a,u,v,t,width):
    """A rational enclosure of u^T exp(tA)v with radius at most width."""
    if not any(action(list(zip(*a)),u)):
        value=dot(u,v)
        return value,value
    mass=sum(map(abs,u))*max(map(abs,v))
    z=abs(t)*max(sum(map(abs,row)) for row in a)
    # exp(tA)v is accumulated term-by-term, while the scalar series
    # mass*exp(z) dominates absolute error in the observation.
    term=v[:]
    cap=mass
    approx=dot(u,term)
    k=0
    while True:
        first=cap*z/(k+1)
        if z<k+2:
            tail=first/(1-z/(k+2))
            if tail<=width:
                return approx-tail,approx+tail
        k+=1
        term=[t*s/k for s in action(a,term)]
        if not any(term):
            return approx,approx
        cap=first
        approx+=dot(u,term)


def lipschitz_bound(a,u,v,hi):
    anorm=max(sum(map(abs,row)) for row in a)
    z=hi*anorm
    ceil_z=(z.numerator+z.denominator-1)//z.denominator
    # The derivative is observed by the row uA. In particular this bound
    # is exactly zero when the observable is constant.
    return sum(map(abs,action(list(zip(*a)),u)))*max(map(abs,v))*(3**ceil_z)


def mesh(a,u,v,lo,hi,rounds):
    """Return only certified answers. An unresolved result is a normal outcome."""
    if hi<lo:
        return {"decision":"no","reason":"empty interval"}
    if lo==0 and dot(u,v)==0:
        return {"decision":"yes","reason":"exact root at 0"}
    lipschitz=lipschitz_bound(a,u,v,hi)
    for k in range(rounds+1):
        n=2**k
        step=(hi-lo)/n
        seen={}
        cover=True
        for j in range(n+1):
            t=lo+j*step
            lower,upper=bounds_at(a,u,v,t,F(1,n))
            if lower==upper==0:
                return {"decision":"yes","reason":"exact zero enclosure","time":t}
            if lower>0: seen[1]=t
            if upper<0: seen[-1]=t
            if len(seen)==2:
                return {"decision":"yes","reason":"opposite certified signs",
                        "witnesses":[seen[-1],seen[1]]}
            # Each left endpoint covers its cell. The last sample serves sign/zero detection.
            if j<n and not (lower>lipschitz*step or upper < -lipschitz*step):
                cover=False
        if cover:
            return {"decision":"no","reason":"certified Lipschitz mesh","depth":k,"bound":lipschitz}
    return {"decision":"unresolved","depth":rounds}


def convex_windows(a,u,v,lo,hi,depth):
    """Produce only query intervals proved to satisfy the curvature promise."""
    query=transform(a,u,v,lo,hi)
    if query["decision"] != "requires-oracle":
        return query
    b,w=query["A"],query["v"]
    bt=list(zip(*b))
    count=2**depth
    step=(hi-lo)/count
    windows=[]
    for spec in query["queries"]:
        row=action(bt,action(bt,spec["u"]))
        derivative_bound=lipschitz_bound(b,row,w,hi)
        for k in range(count):
            c=lo+k*step
            d=c+step
            lower,_=bounds_at(b,row,w,(c+d)/2,F(1,count))
            floor=lower-derivative_bound*step/2
            if floor>0:
                windows.append({"r":spec["r"],"interval":[c,d],"curvature_lower_bound":floor})
    return {"decision":"requires-oracle","depth":depth,"certified_windows":windows}


def demo():
    f=[[0,0,0,0],[1,0,0,0],[0,2,0,0],[0,0,3,0]]
    # f(t)=(t-1)^2(t-2), including a double zero and a simple one.
    data=parse({"A":f,"u":[-2,5,-4,1],"v":[1,0,0,0],"interval":[0,3]})
    result=transform(*data)
    assert result["dimension"]==16 and len(result["queries"])==3
    def exact_nilpotent(mat,row,v,t):
        term=v
        z=dot(row,term)
        for k in range(1,len(mat)+1):
            term=[t*y/k for y in action(mat,term)]
            z+=dot(row,term)
        assert all(x==0 for x in term)
        return z
    for t in (F(0),F(1,2),F(1),F(2),F(5,2)):
        jets=((t-1)**2*(t-2),3*t*t-8*t+5,6*t-8)
        for q in result["queries"]:
            assert exact_nilpotent(result["A"],q["u"],result["v"],t)==sum(z*z for z in jets[:q["r"]])
    assert mesh(*data,6)["decision"]=="yes"
    assert mesh(*parse({"A":[[0,0],[1,0]],"u":[1,1],"v":[1,0],"interval":[0,1]}),4)["decision"]=="no"
    assert transform(*parse({"A":[[1,0],[0,1]],"u":[1,-1],"v":[1,1],"interval":[0,1]}))["decision"]=="yes"
    # g=(t-1)^2 has globally constant second derivative two.
    simple=parse({"A":[[0,0],[1,0]],"u":[-1,1],"v":[1,0],"interval":[0,2]})
    certified=convex_windows(*simple,2)["certified_windows"]
    assert len(certified)==4 and all(win["curvature_lower_bound"]==2 for win in certified)
    print("Exact energy values verified at 5 times across 3 queries; sign, exclusion, identity and four convex-window certificates passed.")


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("input",nargs="?")
    modes=cli.add_mutually_exclusive_group()
    modes.add_argument("--mesh",type=int,metavar="MAX_DEPTH")
    modes.add_argument("--convex-windows",type=int,metavar="DEPTH")
    cli.add_argument("--demo",action="store_true")
    args=cli.parse_args()
    if args.demo:
        demo()
    else:
        if not args.input: cli.error("supply input JSON or --demo")
        if args.mesh is not None and args.mesh<0: cli.error("--mesh must be nonnegative")
        if args.convex_windows is not None and args.convex_windows<0: cli.error("--convex-windows must be nonnegative")
        with open(args.input,encoding="utf-8") as fh: data=parse(json.load(fh))
        if args.convex_windows is not None:
            answer=convex_windows(*data,args.convex_windows)
        elif args.mesh is not None:
            answer=mesh(*data,args.mesh)
        else:
            answer=transform(*data)
        print(json.dumps(answer,default=str,indent=2))
