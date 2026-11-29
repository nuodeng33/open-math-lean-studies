"""Certify the paired B signed filter at the weighted radial escape direction."""
from paired_filter import presentations
from row14_22 import build, FREE
from six_chart import WS


def face(polynomial, free, pivot):
    weights = set()
    terms = []
    if pivot is not None:
        weights.add(WS[pivot])
        terms.append((1 << (pivot-1), False))
    n = len(free)
    for exponent, coefficient in polynomial.terms():
        source_weight = sum(WS[i]*k for i,k in zip(free,exponent[:n]))
        target_weight = sum(j*k for j,k in enumerate(exponent[n:],2))
        weights.add(source_weight+target_weight)
        if target_weight == 0:
            assert not any(exponent[n:])
            mask = sum(1 << (i-1) for i,k in zip(free,exponent[:n]) if k%2)
            terms.append((mask,coefficient<0))
    assert len(weights)==1 and terms, "inhomogeneous equation or no target-free face"
    return weights.pop(),terms


def faces():
    rows={}
    for tag,last in (("first",False),("last",True)):
        for name,free,poly,pivot in presentations(last):
            rows[tag+"_"+name] = face(poly,free,pivot)
    for tag,parts in zip(("R","D"),build()):
        rows[tag] = face(sum(parts),FREE,None)
    assert len(rows)==50
    return rows


if __name__=="__main__":
    rows=faces()
    assignment = sum(1 << (j-1) for j in range(1,25,2))
    print("negative native coordinates",list(range(1,25,2)),"source weights",WS[1:])
    print("row weight positives negatives")
    for name,(weight,terms) in rows.items():
        negative = sum(((mask&assignment).bit_count()%2)^neg for mask,neg in terms)
        positive = len(terms)-negative
        print(name,weight,positive,negative)
        assert positive and (name=="D" or negative),name
    print("all 50 constraints verified with integer parity")
