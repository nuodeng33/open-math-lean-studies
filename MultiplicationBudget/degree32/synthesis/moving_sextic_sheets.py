"""Exact inertia and real conjugation on the 924 labelled truncation sheets."""
from collections import Counter
from itertools import combinations
from math import comb


def orbit(mark):
    return {tuple(sorted((a+i)%4 for a in mark)) for i in range(4)}


def main():
    balanced=0
    allocation=0
    total_order=0
    for i in range(5):
        h=6-i
        for selected in combinations(range(8),h):
            S=set(selected)
            is_balanced=all((a in S)==((a+4)%8 in S) for a in range(4))
            # Coordinates in 1,zeta8,zeta8²,zeta8³.  The same signed mask
            # computes the root sum without the use of complex approximations.
            assert is_balanced==all(int(a in S)-int(a+4 in S)==0 for a in range(4))
            total_order+=comb(4,i)*(h-1+int(is_balanced))
            allocation+=comb(4,i)
            balanced+=comb(4,i)*is_balanced
    assert (allocation,balanced,total_order)==(924,44,2816)
    for m,expected in [(1,[(4,2,0)]),(2,[(2,2,0),(4,0,2)]),(3,[(4,2,0)])]:
        processed=set()
        ans=[]
        for mark in combinations(range(4),m):
            if mark in processed:continue
            O=orbit(mark)
            processed.update(O)
            def fixed(shift):
                return sum(tuple(sorted((-a+shift)%4 for a in lab))==lab for lab in O)
            ans.append((len(O),fixed(0),fixed(-1)))
        assert sorted(ans)==expected
    print("924 sheets, 44 balanced assignments, initial norm multiplicity 2816/8 = 352.")
    print("Orbit length and real counts on the positive/negative octic-root side: (4,2,0), or (2,2,0)+(4,0,2).")


if __name__=="__main__":
    main()
