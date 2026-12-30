"""Exterior invariants for standard real models of Spin(3,d-3), 3 <= d <= 8.
Uses the signed permutation matrices of the eight-axis construction.
All rank lower bounds on the equations use reduction modulo 101.
"""
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'SpinGain'))
from sg_exterior import P, sign, M, OMEGA, degree, scale, clean, F

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def columns(form, size):
    c = [None]*size
    for mask, u in form.items():
        i = (mask & -mask).bit_length()-1
        j = mask.bit_length()-1
        if j < size:
            assert abs(u) == 1 and c[i] is None and c[j] is None
            c[i], c[j] = (j, -u), (i, u)
    assert None not in c
    return tuple(c)


def compose(a, b):
    return tuple((a[i][0], s*a[i][1]) for i, s in b)


def neg(a):
    return tuple((i, -s) for i, s in a)


def model(d, copies, minus=0):
    assert 3 <= d <= 8 and (not minus or d == 6)
    size = 16 if d == 8 else 8 if d == 7 else 4
    mats = []
    for j in range(d):
        row = columns(P[j], size)
        parts = [neg(row) if j == 3 and k < minus else row for k in range(copies)]
        mats.append(tuple((k*size+i, s) for k, p in enumerate(parts) for i, s in p))
    for i, a in enumerate(mats):
        assert compose(a, a) == tuple((j, -1) for j in range(len(a)))
        for j, b in enumerate(mats[:i]):
            ba = compose(b,a)
            assert compose(a,b) == (ba if j < 3 <= i else neg(ba))
    return mats


def act_column(matrix, x):
    y, u = 0, 1
    while x:
        b = x & -x
        x ^= b
        j, s = matrix[b.bit_length()-1]
        bit = 1 << j
        y, u = y | bit, u*s*sign(y,bit)
    return y, u


def deriv_column(matrix, x):
    rem = x
    while rem:
        b = rem & -rem
        rem ^= b
        j, s = matrix[b.bit_length()-1]
        bit, y = 1 << j, x ^ b
        if not y & bit:
            yield y | bit, s*sign(y,b)*sign(y,bit)


def deriv(matrix, form):
    r = {}
    for x,c in form.items():
        for y,s in deriv_column(matrix,x):
            r[y] = r.get(y, 0)+s*c
    return clean(r)


def inspect_forms():
    mats = model(8,1)
    B = [degree(f,4) for f in M]
    for A in mats[:3] + [compose(mats[0], g) for g in mats[3:]]:
        assert not deriv(A, OMEGA)
        for i, p in enumerate(P):
            t = deriv(A,p)
            if not t:
                assert not deriv(A,B[i])
            else:
                j, k = next((j,k) for j,qj in enumerate(P) for k in (-2,2)
                            if scale(k,qj)==t)
                assert deriv(A,B[i]) == scale(k,B[j]),(i,j,k)
    print("Eight-vector fourth-degree entries intertwine all generators.")

def orbits(mats, k):
    n = len(mats[0])
    rotations = mats[:2] + [compose(mats[3], b) for b in mats[4:]]
    orient, total = {}, 0
    for I in combinations(range(n), k):
        x = sum(1 << j for j in I)
        if x in orient:
            continue
        orbit = {x:1}
        todo = [x]
        ok = True
        while todo:
            x = todo.pop()
            for a in rotations:
                y,u = act_column(a,x)
                z = u * orbit[x]
                if y not in orbit:
                    todo.append(y)
                    orbit[y] = z
                elif orbit[y] != z:
                    ok = False
        if ok:
            total += 1
        orient.update({y:(total,s) if ok else None for y,s in orbit.items()})
    return orient, total


def eliminate(P, row):
    p = 101
    while row:
        k = min(row)
        v = row[k]
        basis = P.get(k)
        if basis is None:
            inv = pow(v, -1, p)
            P[k] = {j:t*inv % p for j,t in row.items()}
            return
        for j,t in basis.items():
            z = (row.get(j,0) - v*t) % p
            if z:
                row[j] = z
            elif j in row:
                del row[j]


def bound(d, copies, minus=0, k=4):
    mats = model(d, copies, minus)
    orient,total = orbits(mats,k)
    pivots = {}
    for A in mats[:3]+[compose(mats[0],g) for g in mats[3:]]:
        rows = {}
        for x,c in orient.items():
            if c is None:
                continue
            i,v = c
            for y,s in deriv_column(A,x):
                row = rows.setdefault(y,{})
                row[i] = row.get(i,0)+v*s
        for r in rows.values():
            eliminate(pivots,{j:v%101 for j,v in r.items() if v%101})
    print(d,copies,minus,k,total,len(pivots),total-len(pivots),flush=True)
    return total-len(pivots)


def check():
    inspect_forms()
    cases = [
        (3,1,0,3,1), (4,2,0,6,11), (5,2,0,3,6),
        (6,3,0,0,15), (6,3,1,2,9), (7,2,0,1,6), (8,2,0,2,12),
    ]
    for d,copies,minus,z2,z4 in cases:
        assert bound(d,copies,minus,2) == z2
        assert bound(d,copies,minus,4) == z4 < 22-d
    print("128 PASS. All smaller models excluded.")


if __name__ == "__main__":
    check()
