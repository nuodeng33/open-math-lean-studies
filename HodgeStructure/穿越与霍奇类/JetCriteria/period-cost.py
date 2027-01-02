"""Check the finite counts in period-growth-XXIII by two tableau algorithms."""
from functools import cache
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Use Python without -O")

def parts(n, cap):
    if not n:
        yield ()
    for k in range(min(cap, n), 0, -1):
        for sub in parts(n - k, k):
            yield (k,) + sub

@cache
def tableaux(shape):
    if not shape:
        return 1
    total = 0
    for i, length in enumerate(shape):
        if i + 1 < len(shape) and length == shape[i + 1]:
            continue
        row = (length - 1,) if length > 1 else ()
        total += tableaux(shape[:i] + row + shape[i + 1:])
    den = prod(r - j + sum(s > j for s in shape[i + 1:])
               for i, r in enumerate(shape) for j in range(r))
    assert total * den == factorial(sum(shape))
    return total

def odd(b, j):
    m = j - b
    if m < 0 or m % 2:
        return 0
    shapes = [tuple(2*n + 1 for n in p) + (1,)*(b - len(p))
              for p in parts(m//2, m//2) if len(p) <= b]
    assert set(shapes) == {p for p in parts(j, j) if len(p) == b and all(k % 2 for k in p)}
    return sum(map(tableaux, shapes))

def coeff(n, rho):
    direct = sum(comb(n,i)*comb(n-i,i)*rho**(n-2*i)
                 for i in range(n//2 + 1))
    row = [1]
    for _ in range(n):
        f = [0] * (len(row) + 2)
        for j, a in enumerate(row):
            f[j] += a
            f[j+1] += rho * a
            f[j+2] += a
        row = f
    assert direct == row[n]
    return direct

threshold = 27089339130
assert comb(21, 2)*coeff(19,1) == threshold
assert min(comb(21,j)*coeff(21-j,1) for j in range(3,10)) == 21688800770
assert 2*21688800770 > threshold
assert min(comb(21,10)*coeff(11,2), comb(21,3)*9**8, comb(21,14)*8**7) > threshold
values = []
for b in range(21,14,-1):
    jlist = list(range(b,22,2))
    counts = [odd(b,j) for j in jlist]
    val = sum(comb(21,j)*coeff(21-j,22-b)*odd(b,j) for j in range(b,22))
    print(b, counts, val)
    values.append(val)
assert values == [1,42,2500,131404,6453910,296832060,12781569396]
print("PASS")
