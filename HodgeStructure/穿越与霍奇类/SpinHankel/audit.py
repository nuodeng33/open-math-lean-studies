"""Finite arithmetic checks. These do not check geometric or K-theoretic arguments."""
from collections import Counter
from itertools import permutations
from math import factorial

def moments_test():
    # F_11[t]/(t^4). A companion block and one point give a signed trace.
    p, n = 11, 4

    def moment(i):
        # positive roots of X^2-t, negative point X=1
        a = [-1] + [0]*(n-1)
        if i % 2 == 0 and i//2 < n:
            a[i//2] += 2
        return a

    def minor(indices):
        out = [0]*n
        for perm in permutations(range(len(indices))):
            neg = sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
            v = [(-1)**neg]+[0]*(n-1)
            for a,b in enumerate(perm):
                w = moment(indices[a]+indices[b])
                v = [sum(v[j]*w[i-j] for j in range(i+1)) for i in range(n)]
            out = [(a+b)%p for a,b in zip(v,out)]
        return out

    assert minor(range(3)) != [0]*n
    assert minor(range(4)) == [0]*n

def filtration_test():
    for n in range(1,12):
        for b in range(12):
            seen = Counter()
            for s in range(1,n*(b+1)+1):
                a, ap = b-s//n, b-1-(s-1)//n
                assert (a==ap) == (s%n==0)
                if a!=ap:
                    assert 0 <= a <= b and a-ap==1
                    seen[a]+=1
            assert all(seen[a]==n-1 for a in range(b+1))

def polynomial_test():
    for n in range(2,16):
        for m in range(1,n):
            # P=v^m R and Q=v^n R. Rows are degree n-m derivatives of Q.
            r = n-m
            coeff = [(-1)**j*(j+1) for j in range(r+1)]
            for j in range(r+1):
                row = [0]*(n+1)
                for k in range(j+1):
                    row[n-j+k] = (coeff[k]*factorial(r-k)//factorial(j-k)
                                      *factorial(n+k)//factorial(n+k-j))
                assert row[n-j] and not any(row[:n-j])
            assert (r+1)+(n+1)==(2*n-m)+2

moments_test()
filtration_test()
polynomial_test()
# Primitive 50th roots. g=sigma^5 and g+g^-1 on the 20-space.
residues = [a%10 for a in range(1,50,2) if a%5]
assert Counter(residues)=={1:5,3:5,7:5,9:5}
assert 4*11 < 124 and 20*2*3+1+3 == 124
assert 21+11==42-10
weight = 2**20 * factorial(10)
print("coefficient",weight)
print("degree W for L",124**21*factorial(42))
print("rank lower bound for H=L^3",3**22*124**21*factorial(42))
print("finite checks OK")
