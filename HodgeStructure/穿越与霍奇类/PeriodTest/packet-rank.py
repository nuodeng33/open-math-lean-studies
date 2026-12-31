"""Finite certificates for degree-seven multiplication, by binary elimination.
All coefficient lists are defined by the recurrence in coefficient().
Only Python integers are used. No fitted data or precomputed matrices.
"""
from math import comb

def tuples(k, d):
    if k == 1:
        yield (d,)
        return
    for j in range(d+1):
        for tail in tuples(k-1, d-j):
            yield (j, *tail)

def coefficient(seed):
    state = seed
    while True:
        state = (1664525 * state + 1013904223) % (1 << 32)
        yield state >> 31

def rank(k, m, D, seed):
    assert k >= 1 and D >= 7
    forms = list(tuples(k, 7))
    multipliers = list(tuples(k, D-7))
    allrows = list(tuples(k, D))
    ix = {row:i for i,row in enumerate(allrows)}
    assert len(ix) == comb(D+k-1,k-1)
    random = coefficient(seed)
    pivots = {}
    for _ in range(m):
        support = [u for u in forms if next(random)]
        for v in multipliers:
            z = 0
            for u in support:
                z ^= 1 << ix[tuple(x+y for x,y in zip(u,v))]
            while z:
                i = z.bit_length() - 1
                if i not in pivots:
                    pivots[i] = z
                    break
                z ^= pivots[i]
    return len(pivots), len(ix), m*len(multipliers)

if __name__ == '__main__':
    for params in ((5,15,12,1),(3,7,10,2)):
        got, rows, cols = rank(*params)
        print(params, "rows", rows, "columns", cols, "binary rank", got)
        if got != rows:
            raise SystemExit("rank deficient")
