"""Unramified Frobenius cycle lengths for the verified D1 subset."""
from itertools import combinations
from math import lcm
from pathlib import Path
import json

from flint import nmod_poly


def main():
    doc=json.loads(Path(__file__).with_name("d1-820-rur.json").read_text())
    mods=[nmod_poly(e["modulus"],doc["p"]) for e in doc["entries"]]
    assert all(f.factor()[1]==[(f,1)] for f in mods)
    degrees=sorted(f.degree() for f in mods)
    assert degrees==[1,15,24,31,41,225,483]
    assert lcm(*degrees)==368335800
    isolate=lcm(*(n for n in degrees if n!=41))
    assert isolate%41 and all(isolate%n==0 for n in degrees if n!=41)
    assert sum(n-1 for n in degrees)%2==1
    # Conditional on degree 820, a block containing the unique fixed point
    # must be invariant and have a cardinality dividing 820.
    nontrivial=degrees[1:]
    for size in range(len(nontrivial)+1):
        for subset in combinations(nontrivial,size):
            n=1+sum(subset)
            assert n in (1,820) or 820%n!=0
    print("Seven irreducible factors, Frobenius order multiple of 368335800.")
    print("All 64 block obstructions checked; one power isolates a single 41-cycle.")


if __name__=="__main__":
    main()
