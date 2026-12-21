"""Exact product of the two conjugate evaluations in the exchange-loop proof.
Uses the standard library only.
"""

if not __debug__:
    raise RuntimeError("enable assertions")


def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    c = [0] * max(len(a), len(b))
    for i, t in enumerate(a):
        c[i] += t
    for i, t in enumerate(b):
        c[i] += t
    return trim(c)


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c)


def scale(a, k):
    return trim([x * k for x in a])


def sub(a, b):
    return add(a, scale(b, -1))


# r is represented by [0,1]. For k, arrays of polynomials in r.
def prod(a, b):
    c = [[0]] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = add(c[i + j], mul(x, y))
    return c


D = [[1], [-1, -1]]
D2 = prod(D, D)
E = [p[:] for p in D2]
E[2] = add(E[2], [1])
Q = prod(prod([[-1, 3]], D), E) + [[0]]
for i in range(3):
    Q[i] = sub(Q[i], mul(D2[i], [0, 0, 1]))
    Q[i + 2] = sub(Q[i + 2], E[i])
# For (r-1) k^2 + (r+1)^2 k - (r+1)^2,
# (r-1)^4 Q(k1) Q(k2) via multiplication in rank two.
a = [-1, 1]
b = [1, 2, 1]
c = scale(b, -1)
A, B = Q[3], Q[4]
den = [1]
for term in reversed(Q[:3]):
    den = mul(a, den)
    A, B = sub(mul(den, term), mul(c, B)), sub(mul(a, A), mul(b, B))
# Now A+B*k=(r-1)^3 Q(k).
num = add(sub(mul(a, mul(A, A)), mul(b, mul(A, B))), mul(c, mul(B, B)))
f = [12, 84, 251, 325, -68, -847, -1377, -1749, -2117, -1632, -750, -830, -231, -31]
assert num == scale(mul(mul(den, [0, 0, 1]), list(reversed(f))), -1)
print("factor sign", 1 if num[-1] > 0 else -1)
print("f descending", f)
print("PASS")
