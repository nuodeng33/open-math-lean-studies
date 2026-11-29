"""Exact resultant and discriminant consequences of native B rows 14 and 22.

The target coefficients remain algebraically independent over Q throughout
expansion. Compare formal product supports with the surviving source supports.
"""
from collections import defaultdict
from pathlib import Path
import sys
from time import monotonic
from flint import fmpq_mpoly_ctx

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"alternative"))
from six_chart import FREE, subsystem


def build():
    names = [f"x{i}" for i in FREE]+[f"t{i}" for i in range(2,23)]
    ctx = fmpq_mpoly_ctx.get(names)
    gens = ctx.gens()
    z = FREE.index(10)
    assert FREE == [1,2,4,5,6,9,10,11,12,15,19,20]
    source = [ctx.constant(0)]*25
    for idx,g in zip(FREE,gens):
        source[idx]=g
    target=[ctx.constant(1),ctx.constant(0),*gens[len(FREE):]]
    residual=subsystem(source,target,22)[1]
    def split(poly):
        out = defaultdict(dict)
        for m,v in poly.terms():
            e=list(m); power=e[z]; e[z]=0
            out[power][tuple(e)] = v
        return [ctx.from_dict(out[i]) for i in range(max(out)+1)]
    c,ell = split(residual[14])
    d,b,a = split(residual[22])
    assert not (residual[14]-(ell*gens[z]+c))
    assert not (residual[22]-(a*gens[z]**2+b*gens[z]+d))
    return (a*c*c, -b*c*ell, d*ell*ell), (b*b,-4*a*d)


def support(poly):
    return {tuple(m[:len(FREE)]) for m,_ in poly.terms()}


def compare(parts):
    true = sum(parts)
    assert true
    formal = set()
    for term in parts:
        formal.update(support(term))
    surviving=support(true)
    lost=formal-surviving
    print("full monomials, surviving source support, formal source support, lost",len(true),
          len(surviving),len(formal),len(lost),flush=True)
    return true, surviving, lost


def verify_resultant(parts, remaining, lost):
    direction=(1,1,1,1,1,1,1,-1,1,1,-2,1)
    removed=(0,0,0,0,0,0,0,1,0,0,1,0)
    score=lambda m:sum(t*k for t,k in zip(direction,m))
    formal=remaining|lost
    assert min(map(score,remaining)) == -2
    assert min(map(score,formal)) == -3
    assert {m for m in formal if score(m)==-3} == {removed}
    ctx=parts[0].context()
    t2,t4=ctx.gens()[12],ctx.gens()[14]
    coeff=-t2**5/16+t2**3*t4/2-t2*t4**2
    for f,expected in zip(parts,(ctx.constant(0),coeff,-coeff)):
        extracted=ctx.from_dict({(0,)*12+m[12:]:v for m,v in f.terms() if m[:12]==removed})
        assert extracted==expected
    print("formal minimum -3 only at x11*x19; surviving minimum -2",flush=True)


def verify_discriminant(remaining,lost):
    assert len(lost)==1
    m=next(iter(lost))
    assert any(tuple(2*k-i for k,i in zip(m,x)) in remaining for x in remaining)
    print("the single removed D exponent is a midpoint of surviving exponents",flush=True)


if __name__=="__main__":
    start=monotonic()
    for label,parts in zip(("R","D"),build()):
        print(label,flush=True)
        q,s,m=compare(parts)
        if label=="R":
            verify_resultant(parts,s,m)
        else:
            verify_discriminant(s,m)
    print("elapsed",monotonic()-start)
