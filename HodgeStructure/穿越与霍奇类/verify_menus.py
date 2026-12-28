"""Check the interval assignment in Note 96 and the counts in Note 102.

Each free input lies to the left or right of a slot, or inside its
transition interval. Endpoints belong to one of the outside gaps.
Use an ordered multiset of positions. Labels are independent of order.
"""
from itertools import combinations_with_replacement
from fractions import Fraction as Q
from math import comb

def check(m,b):
    n=m+b
    checked=0
    for p in combinations_with_replacement(range(2*n+1),b):
        # Odd bins are transition interiors, even bins the closed gaps.
        clear={j for j in range(1,n+1) if 2*j-1 not in p}
        assignments=[j - sum(k < 2*j-1 for k in p) for j in sorted(clear)]
        assert set(range(1,m+1)).issubset(assignments)
        height=0
        seen=[]
        for j in range(1,n+1):
            height -= p.count(2*j-2)
            changes=p.count(2*j-1)
            height += 1-changes
            if changes==0:
                seen.append(height)
        height-=p.count(2*n)
        assert height==m and seen==assignments
        checked+=1
    assert checked==comb(2*n+b,b)
    return checked

def main():
    if not __debug__: raise RuntimeError("Run without -O")
    assert Q(191,243)-Q(181,256)==Q(4913,62208)
    for e,a,h in [(Q(1,9),Q(2,3),Q(191,243)),(Q(-1,9),Q(3,4),Q(181,256))]:
        assert 4*a*a+3*e*a==2 and (a*a-1)**2+a*a+e*a**3==h
    total=sum(check(m,b) for b in range(6) for m in range(1,9))
    print("Slot and rank counts checked",total)
    assert 2*sum(comb(9,k) for k in range(2))==20
    for q in range(1,50):
        r=q%2
        colors=5*(q//2)+3*r
        assert colors==(5*q+1)//2
    print("PASS")
if __name__=="__main__": main()
