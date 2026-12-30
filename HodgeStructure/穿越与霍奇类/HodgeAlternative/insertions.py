"""Independent finite checks for 25--27. Uses only the Python standard library."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod


def partitions(n, lo=1):
    if not n:
        yield ()
    for i in range(lo, n+1):
        for p in partitions(n-i, i):
            yield (i,)+p


def choose(n, k):
    if k < 0:
        return 0
    return comb(n, k) if n >= 0 else (-1)**k*comb(k-n-1, k)


@cache
def boxes(cycles, capacities, R, t):
    # R^(k-1) * character(t/R), evaluated by ordered boxes.
    def place(c, lengths, counts):
        if not c:
            if any(lengths):
                return 0
            return prod((R+t*x)**(r-1) for x, r in zip(capacities, counts))
        z = 0
        for i, room in enumerate(lengths):
            if room >= c[0]:
                lengths[i] -= c[0]
                counts[i] += 1
                z += place(c[1:], lengths, counts)
                lengths[i] += c[0]
                counts[i] -= 1
        return z
    return R**(len(capacities)-1)*place(
        cycles, list(capacities), [0]*len(capacities))


@cache
def operator(cycles, capacities, power):
    # Successive cuts on the characteristic, by merging two cycles of its test.
    if power == 0:
        return boxes(cycles, capacities, 1, 0)
    answer = 0
    for i in range(len(cycles)):
        for j in range(i):
            merged = cycles[i]+cycles[j]
            remaining = [z for u, z in enumerate(cycles) if u not in (i, j)]
            shape = tuple(sorted(remaining+[merged]))
            answer += merged*operator(shape, capacities, power-1)
    return answer


def cycles_formula(left, right, R, t):
    sums = [Q(0), Q(0)]
    for C in partitions(sum(left)):
        z = prod(C)*prod(factorial(v) for v in Counter(C).values())
        factor = Q(boxes(C, left, R, t)*boxes(C, right, R, t), z)
        sums[0] += factor*R*R
        sums[1] += factor*sum(j*j for j in C)
    return tuple(sums)


@cache
def matrices(left, right):
    def next_row(cap, cols):
        if not cols:
            if not cap:
                yield ()
            return
        for j in range(min(cap, cols[0])+1):
            for rest in next_row(cap-j, cols[1:]):
                yield (j,)+rest
    if len(left) == 1:
        return ((right,),)
    out = []
    for row in next_row(left[0], right):
        cols = tuple(x-y for x, y in zip(right, row))
        out.extend((row,)+rest for rest in matrices(left[1:], cols))
    return tuple(out)


def val(x, p):
    if not x:
        return 10000
    r = Q(x)
    if r.denominator != 1:
        return val(r.numerator, p)-val(r.denominator, p)
    n = r.numerator
    v = 0
    while not n % p:
        n //= p
        v += 1
    return v


def terms(left, right, R, t, M):
    # Cancel the entire row and column denominator before evaluating any zero.
    u = [R+t*a for a in left]
    v = [R+t*b for b in right]
    head = prod(x**(sum(m > 0 for m in row)-1)
                for x, row in zip(u, M))
    head *= prod(y**(sum(m > 0 for m in col)-1)
                 for y, col in zip(v, zip(*M)))
    cells = [(x*y, m) for x, row in zip(u, M) for y, m in zip(v, row) if m]
    factors = [Q(choose(w+m-1, m-1), m) for w, m in cells]
    head *= R**(len(left)+len(right)-2)
    yield head*R*R*prod(factors)
    for i, (w, m) in enumerate(cells):
        yield head*choose(w+m, m-1)*prod(factors[:i]+factors[i+1:])


def checks(n, shapes, R, t):
    B = n+((n+1)*R-n*t)**2
    constraints = []
    for p in (2, 3, 5, 7):
        V = val(R, p)
        if V:
            e = sum(B % p**j < (n-1) % p**j for j in range(1, V+1))
            constraints.append((p, V-val(n, p), e))
    count = 0
    for i, left in enumerate(shapes):
        for right in shapes[:i+1]:
            b0 = b1 = Q(0)
            for M in matrices(left, right):
                x, *y = terms(left, right, R, t, M)
                b0 += x
                b1 += sum(y)
                for p, v, e in constraints:
                    assert val(x, p) >= v
                    assert all(val(z, p) >= e for z in y)
                count += 1
            assert (b0, b1) == cycles_formula(left, right, R, t)
    return count


def main():
    count = cases = 0
    for n in range(2, 8):
        shapes = list(partitions(n))
        for C in shapes:
            for L in shapes:
                for t in (-2, 1):
                    lhs = sum(Q(operator(C, L, u)*t**u, factorial(u))
                              for u in range(len(C)))
                    assert lhs == boxes(C, L, 1, t)
                    cases += 1
        for R, t in [(8*n, -1), (7*n, 2), (3*n, -2), (12, -3)]:
            count += checks(n, shapes, R, t)
    print("Cut and character checks", cases)
    print("Individual matrices with tested valuations", count)
    print("Agreement with both cycle sums")


if __name__ == "__main__":
    main()
