"""Emit a real-closed-field sentence asking for an open hole, not a bad point.

SAT would mean an open box misses every exactly-degree-d program; UNSAT
would mean same-degree density. An untrusted solver answer alone would
require a reproducible proof before a new Lean claim. No discretization of
weights, coefficient bounds, normalization, or generic-rank assumption is
used. This raw encoding is independent of the three-chart classification.
"""
import argparse
from pathlib import Path


def added(terms):
    terms=[t for t in terms if t!="0"]
    if not terms:return "0"
    if len(terms)==1:return terms[0]
    return "(+ "+" ".join(terms)+")"

def times(a,b):
    if "0" in (a,b):return "0"
    if a=="1":return b
    if b=="1":return a
    return f"(* {a} {b})"

def sentence(gates, degree, fixed=None, radius=None):
    if gates<0 or degree<0 or gates>9:raise ValueError("Unsupported circuit size")
    if (fixed is None)!=(radius is None):raise ValueError("Specify both center and radius")
    if fixed is not None and (len(fixed)!=degree+1 or fixed[-1]==0 or radius<=0):
        raise ValueError("Invalid box")
    parameters=[]
    layers=[]
    registers=[["1"],["0","1"]]
    def lin(label):
        co=[f"{label}w{i}" for i in range(len(registers))]
        parameters.extend(co)
        terms=[]
        for k in range(max(map(len,registers))):
            terms.append((f"{label}c{k}",added([times(w,reg[k]) for reg,w in zip(registers,co) if k<len(reg)])))
        return terms
    for stage in range(gates):
        l=lin(f"a{stage}");r=lin(f"b{stage}");layers.append(l+r)
        prod=[]
        for k in range(len(l)+len(r)-1):
            terms=[times(l[i][0],r[k-i][0]) for i in range(len(l)) if 0<=k-i<len(r)]
            prod.append((f"g{stage}c{k}",added(terms)))
        layers.append(prod);registers.append([n for n,_ in prod])
    out=lin("out");layers.append(out)
    y=[f"y{i}" for i in range(degree+1)]
    req=["false"] if degree>=len(out) else [f"(not (= {out[degree][0]} 0))"]
    req += [f"(= {n} 0)" for n,_ in out[degree+1:]]
    for i,yi in enumerate(y):
        ci=out[i][0] if i<len(out) else "0"
        req.extend([f"(< (- {yi} {ci}) radius)", f"(< (- {ci} {yi}) radius)"])
    body="(and "+" ".join(req)+")"
    for layer in reversed(layers):
        assignments=" ".join(f"({n} {expr})" for n,expr in layer)
        body=f"(let ({assignments})\n{body})"
    def decl(names):return " ".join(f"({n} Real)" for n in names)
    body=f"(not (exists ({decl(parameters)})\n{body}))"
    if fixed is None:
        body=f"(exists ({decl(y+['radius'])}) (and (not (= {y[-1]} 0)) (> radius 0)\n{body}))"
    else:
        from fractions import Fraction
        def const(x):
            v=Fraction(x)
            a=str(abs(v.numerator)) if v.denominator==1 else f"(/ {abs(v.numerator)} {v.denominator})"
            return f"(- {a})" if v<0 else a
        values=" ".join(f"({n} {const(v)})" for n,v in zip(y+['radius'],list(fixed)+[radius]))
        body=f"(let ({values})\n{body})"
    return "(set-logic NRA)\n(assert "+body+")\n(check-sat)\n"


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--gates",type=int,default=6)
    ap.add_argument("--degree",type=int,default=32)
    ap.add_argument("--output",type=Path,required=True)
    args=ap.parse_args()
    args.output.write_bytes(sentence(args.gates,args.degree).encode("ascii"))
