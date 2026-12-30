"""Exact numerical checks for the matching and support notes."""
from math import factorial
from pathlib import Path

M = factorial(21)//(2**10*factorial(10))
old = M*2**21
new = M*2**11
group = 2**21*factorial(21)
per_edge_pattern = 2**10*factorial(10)
assert old*per_edge_pattern==group
assert M == 13749310575
assert new == 28158588057600
assert old//new == 1024
assert group//M == 2**31*factorial(10)

D0 = factorial(21)*2**20
Dmin = factorial(20)*2**19
lower = M*Dmin//4
assert D0//Dmin==42
assert lower > 80000000*D0
s = Path(__file__).with_name("167-degree.md").read_text(encoding="utf8")
assert str(lower) in s.replace("\\,","")
assert 44**21*factorial(42)-old*D0 >= lower
assert 124**21*factorial(42)-new*D0 >= lower
assert 21*20//2 == 210 and 2*10==20
assert 1+20*2+3==44 and 1+20*2*3+3==124
# t = lambda^5, lambda primitive of order fifty. det != 0 iff t^4 != 1.
for a in range(1,50,2):
    if a%5:
        assert (5*a*4)%50 != 0
print("matchings", M, "original", old, "retained", new)
print("required degree",lower,"ratio floor",lower//D0)
