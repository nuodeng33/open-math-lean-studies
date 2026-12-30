"""Integer bounds for the Euler product in 09-density.md. Python 3 only."""
from math import isqrt

N = 2_000_000
S = 10**22
prime = bytearray([1]) * (N+1)
for p in range(2, isqrt(N)+1):
    if prime[p]:
        prime[p*p::p] = bytes((N-p*p)//p+1)

lo = hi = S
for p in range(2, N+1):
    if not prime[p]:
        continue
    if p == 97:
        numer = (p+1)*p**19 + (p-1)*p**9 - 2
        denom = 2*(p**22 - 1)
    elif p == 2 or pow(p, 48, 97) == 96:
        numer = p**20 - 1
        denom = p**22 - 1
    else:
        continue
    assert 0 < numer < denom
    lo = lo*(denom-numer)//denom
    hi = (hi*(denom-numer)+denom-1)//denom
# For p>N the deficiency is <1/p**2. The missing product is >=1-1/N.
lo = lo*(N-1)//N
print("0.%022d <= L <= 0.%022d" % (lo, hi))
