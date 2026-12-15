"""L01: exact diagnostics, not a search for extremizers. Stdlib only."""
from fractions import Fraction as F


def mat(m, n, f):
    return [[F(f(i, j)) for j in range(n)] for i in range(m)]


def eye(n):
    return mat(n, n, lambda i, j: int(i == j))


def times(a, b):
    assert len(a[0]) == len(b)
    return mat(len(a), len(b[0]), lambda i, j:
               sum(a[i][k]*b[k][j] for k in range(len(b))))


def add(a, b, sign=1):
    assert (len(a), len(a[0])) == (len(b), len(b[0]))
    return mat(len(a), len(a[0]), lambda i, j: a[i][j]+sign*b[i][j])


def hcat(a, b):
    assert len(a) == len(b)
    return [x+y for x, y in zip(a, b)]


def reduce_matrix(a):
    a = [row[:] for row in a]
    k = 0
    for c in range(len(a[0])):
        r = next((i for i in range(k, len(a)) if a[i][c]), None)
        if r is None:
            continue
        a[k], a[r] = a[r], a[k]
        a[k] = [x/a[k][c] for x in a[k]]
        for i in range(len(a)):
            if i != k and a[i][c]:
                a[i] = [x-a[i][c]*y for x, y in zip(a[i], a[k])]
        k += 1
        if k == len(a):
            break
    return k, a


def inverse(a):
    n = len(a)
    assert n == len(a[0])
    _, b = reduce_matrix(hcat(a, eye(n)))
    assert [row[:n] for row in b] == eye(n)
    return [row[n:] for row in b]


def rank(a):
    return reduce_matrix(a)[0]


for m, n in [(2, 3), (3, 2)]:
    width = max(m, n)
    ap, bp = eye(width)[:m], eye(width)[:n]
    # L+ is diag(3,2) rotated by a 3-4-5 orthogonal matrix, padded.
    l2 = [[F(59, 25), F(12, 25)], [F(12, 25), F(66, 25)]]
    lp = mat(m, m, lambda i, j: l2[i][j] if max(i, j)<2 else 0)
    z11 = add(lp, eye(m))
    negz12 = mat(m, n, lambda i, j: l2[i][j] if max(i, j)<2 else 0)
    assert times(lp, ap) == times(negz12, bp)
    # At p=8/5, P_sigma=diag(1,4^(-5),0*) has support power
    # P_sigma^(s-1)=diag(1,4,0*).  Take alpha+=1, alpha_sigma=-1.
    ps_pow = mat(m, m, lambda i, j:
                 [1, 4, 0][i] if i == j else 0)
    ls = add(z11, ps_pow)
    assert times(lp, ls) != times(ls, lp)
    d = times(inverse(ls), negz12)
    aa = mat(m, n, lambda i, j: [1, F(1, 32), 0][i] if i == j else 0)
    b2 = times(inverse([row[:2] for row in d[:2]]),
               [row[:2] for row in aa[:2]])
    bb = mat(n, n, lambda i, j:
             b2[i][j] if max(i, j)<2 else int(i == j))
    assert times(ls, aa) == times(negz12, bb)
    assert times(d, bb) == aa
    assert rank(aa) == 2 and rank(bb) == n
    z = add(ap, times(d, bp), -1)
    assert z == times(inverse(ls), times(add(ls, lp, -1), ap))
    assert rank(z) == m
    joint = hcat(ap, aa)+hcat(bp, bb)
    zero_case = hcat(ap, mat(m,n,lambda i,j:0))+hcat(bp, bb)
    assert rank(joint) == rank(zero_case) == m+n
    print((m, n), "rank(+),rank(signed),rank(joint),rank(zero case):",
          rank(ap+bp), rank(aa+bb), rank(joint), rank(zero_case))

# One empty right coordinate: delta=t^10 and s=4/5, so delta^s=t^8.
# At Q=diag(1,0), eps=1/31, tr M_eps(Q)^s has diagonal increment
# bounded by 2*delta (tangent inequality, (1/31)^(-1/5)<2).
assert F(1, 31) > F(1, 2)**5
assert F(4, 5)*2*F(33, 31) < 2
for t in (F(1,4), F(1,8), F(1,16)):
    delta, new_power = t**10, t**8
    assert delta**4 == new_power**5
    assert 2*delta < new_power
print("positive-slot cost test: OK")
