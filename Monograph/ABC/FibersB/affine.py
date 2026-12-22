"""Integer coefficients and modular full-rank witnesses for two ordered B charts.

Run with Python 3.10 or later. No imports from the project or third-party modules.
"""
from collections import Counter, defaultdict
from itertools import product
from math import isqrt

DS = [6, 5, 4, 3, 2, 1, 0]
TS = [10, 9, 8, 6, 5, 4, 3, 2, 1, 0]
E = [4, 2, 1, 0]
WX = ([8-i for i in DS] + [12-i for i in TS] + [4]
      + [12-i for i in E] + [20-i for i in E] + [24])
WY = [*range(2, 28), 29]
P = 65521


def add(*args):
    result = Counter()
    for a in args:
        result.update(a)
    return {k:v for k,v in result.items() if v}


def mul(f, g):
    result = Counter()
    for (i, a), c in f.items():
        for (j, b), d in g.items():
            result[i+j, tuple(sorted(a+b))] += c*d
    return {k:v for k,v in result.items() if v}


def scale(f, n):
    return {k:n*v for k,v in f.items()}


def block(slots, offset):
    return {(k, (i+offset,)): 1 for i,k in enumerate(slots)}


def polynomial(symmetric):
    # The key (i, m) means X^i times the source monomial with index tuple m.
    D = add({(8, ()): 1}, block(DS, 0))
    # D3 + D6*T9 + D5*(T10 - 2*D6)
    T = add({(12, ()):1, (7,(3,)):1, (7,(0,8)):1,
             (7,(1,7)):1, (7,(0,1)):-2}, block(TS, 7))
    Q = add(mul({(0,(17,)):1}, D), block(E,18))
    V = block(E,22)
    K = mul({(0,(26,)):1}, D)
    if symmetric:
        f = add(mul(D, add(mul(T,T),scale(mul(Q,Q),-1))), mul(add(T,Q),V), K)
    else:
        f = add(mul(D,mul(T,add(T,Q))), mul(T,V), K)
    assert f.pop((32, ())) == 1
    assert all(i != 31 for i,m in f)
    f = {(32-i-2 if i != 3 else 26, m):v for (i,m),v in f.items() if i not in E}
    assert set(i for i,m in f) == set(range(27))
    for (i,m),v in f.items():
        assert sum(WX[j] for j in m) == WY[i] and v != 0
    return f


def equations(f):
    # Rows are indexed by an output row and a source monomial.
    # Columns (side,i,j) are the coefficients of x_j or y_j in
    # vector-field component i. The index j=27 denotes the constant 1.
    rows = defaultdict(Counter)
    for (i,m),v in f.items():
        for k,idx in enumerate(m):
            short = m[:k] + m[k+1:]
            rows[i,short][0,idx,27] += v
            for j in range(27):
                rows[i,tuple(sorted(short+(j,)))][0,idx,j] += v
        for h in range(27):
            rows[h,m][1,h,i] -= v
    for h in range(27):
        rows[h,()][1,h,27] -= 1
    return rows


def check(symmetric, jet):
    f = polynomial(symmetric)
    if jet:
        f = {(i,m):c for (i,m),c in f.items() if sum(WX[j]%2 for j in m) <= 1}
    # Read the coefficient of the square of input slot T10 or M10 (=7).
    sq = defaultdict(dict)
    for (i,m),c in f.items():
        if m.count(7) == 2:
            sq[32-WY[i]][tuple(j for j in m if j != 7)] = c
    assert sq[28] == {():1} and sq[26] == {(0,):1} and sq[25] == {(1,):3}
    assert sq[24] == {(2,):1} and sq[21] == {(5,):1, (1,2):2}
    assert sq[22] == ({(4,):1} if jet else {(4,):1,(1,1):3})
    assert sq[20] == ({(6,):1} if jet else {(6,):1,(0,1,1):1,(1,3):2})
    assert f[(14,(12,12))] == 1  # output 16 is quadratic in input M4 or T4
    eqns = equations(f)
    weights = [WX, WY]
    pivots = {}
    for original in eqns.values():
        # Direct exact check of the nonzero Euler kernel before reduction.
        assert sum(v*weights[s][i] for (s,i,j),v in original.items() if i==j) == 0
        if jet:
            assert sum(v*(weights[s][i]%2) for (s,i,j),v in original.items() if i==j) == 0
        row = {key:c%P for key,c in original.items() if c%P}
        while row:
            col = min(row)
            if col not in pivots:
                r = pow(row[col], -1, P)
                pivots[col] = {key:(c*r)%P for key,c in row.items()}
                assert pivots[col][col] == 1
                break
            factor = row[col]
            for key,c in pivots[col].items():
                val = (row.get(key,0) - factor*c)%P
                if val:
                    row[key] = val
                else:
                    row.pop(key,None)
            assert col not in row
    columns = set(product(range(2),range(27),range(28)))
    assert len(columns) == 1512
    omitted = {(1,26,26)}
    if jet:
        omitted.add((1,25,25))
    assert len(pivots) == 1512 - len(omitted) and columns - set(pivots) == omitted
    print('G0' if jet else 'F', 'symmetric' if symmetric else 'ordered',
          'terms', len(f), 'equations', len(eqns), 'rank', len(pivots), 'mod', P)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without optimization so every assertion runs.')
    assert len(WX) == len(WY) == 27
    assert sum(WX) == 249 and sum(WY) == 406
    assert all(P%d for d in range(2, isqrt(P)+1))
    for jet, symmetric in product((False,True), (True,False)):
        check(symmetric, jet)
