"""Rebuild the two optional lookup numbers used in TriCore.
No collision-freeness assumption. Lean checks each input against the lookup.
"""
from math import gcd
from pathlib import Path
M,N=263,1713
U=[i for i in range(1,70) if gcd(i,140)==1]
def piece(a):
    if a%7==0 or a%5==0:return 0
    def first(x):return (x%5==1)-(x%5==4)
    if a%4==0:return 2*first(2*a)
    if a%2==0:return 2*(first(4*a)-first(2*a))
    return first(8*a)-first(4*a)

def pack(s,b):
    h=0
    for i in s:h=b*h+i
    return h

buckets=[{} for _ in range(M)]
for a in range(1,47):
    for b in range(a,(140-a)//2+1):
        t=(a,b,140-a-b)
        h=pack((sum(k*i%140 for i in t) for k in U),512)
        y=sum(map(piece,t))%4
        assert buckets[h%M].setdefault(h%N,y)==y
step=[0]*M
value=[-1]*N
for j in sorted(range(M),key=lambda j:-len(buckets[j])):
    d=buckets[j]
    n=next(n for n in range(N) if all(value[(n+k)%N] in (-1,h) for k,h in d.items()))
    step[j]=n
    for k,h in d.items():value[(n+k)%N]=h

s=(Path(__file__).parent/'FermatTriples'/'TriCore.lean').read_text('utf-8')
assert str(pack(reversed(step),4096)) in s
assert str(pack((max(0,z) for z in reversed(value)),4)) in s
print("both witnesses reconstructed")
