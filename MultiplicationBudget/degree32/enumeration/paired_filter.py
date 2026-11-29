"""Emit the paired signed tropical B filter in the same 24 native coordinates.

Use python-flint 0.9.0. Signed ties are necessary conditions for real Puiseux
points with all source coordinates nonzero. A feasible model does not lift
automatically. This emitter keeps interior terms and exact collected signs.
"""
from argparse import ArgumentParser
from pathlib import Path
from row14_22 import build
from six_chart import CHART, WS, WT
from normalize import shape
from eliminate import inverse_series_chart
from flint import fmpq_mpoly_ctx


def presentations(last):
    choices = {}
    for j,w in enumerate(WS):
        if w in WT:
            v=shape(CHART,[int(i==j) for i in range(25)])[WT.index(w)]
            if v:
                choices.setdefault(w,[]).append((j,v))
    piv={w:v[-1 if last else 0] for w,v in choices.items()}
    free=sorted(set(range(25))-{j for j,_ in piv.values()})
    assert 0 not in free and piv[1][0]==0 and len(free)==12
    ctx=fmpq_mpoly_ctx.get([f"p{j}" for j in free]+[f"t{i}" for i in range(2,30)])
    gs=ctx.gens()
    x=[ctx.constant(0)]*25
    for j,g in zip(free,gs):
        x[j]=g
    target=[ctx.constant(1),ctx.constant(0),*gs[len(free):]]
    for w in WT:
        F=inverse_series_chart(CHART,x,w,target)
        if w in piv:
            j,c=piv[w]
            x[j]=-F/c
            if j:
                yield f"p{j}",free,-x[j],j
        else:
            yield f"r{w}",free,F,None


def collected(poly, projector, profile, signs):
    n=len(projector)
    vals=[32**30*(-int(j==29) if profile==1 else -j*j)+32**j for j in range(2,30)]
    target_neg=[bool(signs and (j//3)%2) for j in range(2,30)]
    keep={}
    for exp,coeff in poly.terms():
        alpha=tuple((idx,k) for idx,k in zip(projector,exp[:n]) if k)
        beta=exp[n:]
        assert all(v<32 for v in beta)
        h=sum(l*t for l,t in zip(vals,beta) if t)
        s=(coeff<0) ^ bool(sum(v for v,b in zip(beta,target_neg) if b)%2)
        old=keep.get(alpha)
        if old is None or h<old[0]:
            keep[alpha]=(h,s)
        elif h==old[0]:
            raise ValueError("target valuation collision within one source monomial")
    return keep


def integer(k):
    return str(k) if k>=0 else f"(- {-k})"


def add(terms):
    return "(+ "+" ".join(terms)+")" if len(terms)>1 else terms[0] if terms else "0"


def xor(terms):
    return "(xor "+" ".join(terms)+")" if len(terms)>1 else terms[0] if terms else "false"


def emit_row(out,name,terms,inequality):
    floor="m_"+name
    out.write(f"(declare-const {floor} Real)\n")
    positive=[]; negative=[]
    for i,(alpha,(h,neg)) in enumerate(sorted(terms.items())):
        height=add(([integer(h)] if h else [])+
                   [f"v{j}" if k==1 else f"(* {k} v{j})" for j,k in alpha])
        sign=xor([f"s{j}" for j,k in alpha if k%2]+(["true"] if neg else []))
        tid=f"{name}_{i}"
        out.write(f"(define-fun t{tid} () Real {height})\n(define-fun n{tid} () Bool {sign})\n")
        out.write(f"(assert (<= {floor} t{tid}))\n")
        positive.append(f"(and (= {floor} t{tid}) (not n{tid}))")
        if not inequality:
            negative.append(f"(and (= {floor} t{tid}) n{tid})")
    out.write("(assert (or "+" ".join(positive)+"))\n")
    if not inequality:
        out.write("(assert (or "+" ".join(negative)+"))\n")


def write_model(path,profile,signs):
    with path.open("w",encoding="ascii",newline="\n") as out:
        out.write("(set-logic QF_LRA)\n(set-option :produce-models true)\n")
        for j in range(1,25):
            out.write(f"(declare-const v{j} Real)\n(declare-const s{j} Bool)\n")
        for tag,last in (("first",False),("last",True)):
            for name,free,F,pivot in presentations(last):
                terms=collected(F,free,profile,signs)
                if pivot is not None:
                    assert ((pivot,1),) not in terms
                    terms[((pivot,1),)]=(0,False)
                emit_row(out,tag+name,terms,False)
        for label,parts in zip(("R","D"),build()):
            # Expansion precedes every source projection or target specialization.
            F=sum(parts)
            if F:
                from six_chart import FREE
                terms=collected(F,FREE,profile,signs)
                emit_row(out,label,terms,label=="D")
        variables=[f"{prefix}{j}" for j in range(1,25) for prefix in ("v","s")]
        out.write("(check-sat)\n(get-value ("+" ".join(variables)+"))\n")
    print("profile",profile,"target sign pattern",signs,"SMT bytes",path.stat().st_size,flush=True)


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("output",type=Path)
    cli.add_argument("--profile",type=int,choices=(1,2),default=1)
    cli.add_argument("--signs",type=int,choices=(0,1),default=0)
    args=cli.parse_args()
    write_model(args.output,args.profile,args.signs)
