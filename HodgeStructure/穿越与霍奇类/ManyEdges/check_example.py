"""An explicit six-point set that works simultaneously at every prime power."""
from itertools import combinations
from math import isqrt

B = [0,552264081209389,373475012963355,711131215211755,536781095159424,216628157490392]


def prime(p):
    return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))


def test(i,j,p):
    return ((B[i]-B[j]) % p == 0 and (B[i]-B[j]) % (p*p) != 0
            and all((B[k]-B[l]) % p for k,l in combinations(range(len(B)),2)
                    if (i,j) != (k,l)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not use -O")
    print("marks", *B)
    for i,j in combinations(range(len(B)),2):
        ps = [p for p in range(2,100000) if (B[i]-B[j]) % p == 0
              and prime(p) and test(i,j,p)]
        assert len(ps) >= 2
        print(i+1,j+1,*ps[:2])
