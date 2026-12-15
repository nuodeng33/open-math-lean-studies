"""Finite exact diagnostics for L01a, not an extremum or a conjecture proof."""
from fractions import Fraction as F


def rank(rows):
    a = [list(map(F, r)) for r in rows]
    k = 0
    for i in range(len(a[0])):
        j = next((j for j in range(k, len(a)) if a[j][i]), None)
        if j is None:
            continue
        a[j], a[k] = a[k], a[j]
        for j in range(k + 1, len(a)):
            f = a[j][i] / a[k][i]
            a[j] = [x - f*y for x, y in zip(a[j], a[k])]
        k += 1
    return k


# m=2, n=3. The shared null vector is (1,0;1,0,0).
# These synthetic ranges are not asserted to satisfy the full Euler system.
positive = [(1,0,0), (0,1,0), (-1,0,0), (0,1,0), (0,0,1)]
for d in (0, 2):
    signed = [(0,0), (d,0), (0,0), (1,0), (0,1)]
    joint = [p+q for p, q in zip(positive, signed)]
    assert all(x+y == 0 for x, y in zip(joint[0], joint[2]))
    assert rank(positive[:2]) == 2 and rank(positive[2:]) == 3
    assert rank(joint) == 2 + rank(signed[2:]) == 4
    assert rank(signed[:2]) == (1 if d else 0)
print("support rank 4/5 with zero or nonzero signed slot: OK")

# p=3/2, s=3/4. R=4 times the coordinate inclusion C^2 -> C^3.
# D=diag(1,16,81), P=R* D R=diag(16,256), alpha/beta=2.
for i in (1, 2):
    d, p = i**4, (2*i)**4
    assert p == 4*d*4
    assert F(1, i)*4 == 4*2*F(1, 2*i)            # D^(-1/4) R = R 2 P^(-1/4)
    assert d*4 == 4*F(1, 2)**4*p and 4**2 == 2**4
print("inverse-power intertwining on a rectangular graph: OK")


# Complete scalar polynomial identity, not sampling: s=3/4 and y=t^3.
# (1-y^(1/s))^3 - (1-y)^3 (1+y) = t^3(1-t)^3(t+1)(2t^2+t+2).
def prod(*polys):
    out = [1]
    for p in polys:
        v = [0]*(len(out)+len(p)-1)
        for i, x in enumerate(out):
            for j, y in enumerate(p):
                v[i+j] += x*y
        out = v
    return out


a, b, c = [1,0,0,0,-1], [1,0,0,-1], [1,-1]
lhs = [x-y for x, y in zip(prod(a,a,a), prod(b,b,b,[1,0,0,1]))]
rhs = prod([0,0,0,1], c,c,c,[1,1],[2,1,2])
assert lhs == rhs + [0]*(len(lhs)-len(rhs))
print("scalar derivative polynomial identity at p=3/2: OK")
