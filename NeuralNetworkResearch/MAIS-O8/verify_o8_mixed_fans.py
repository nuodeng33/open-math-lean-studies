"""Exact finite comparisons for L56-MIXED-FANS.md, Python 3.10+, standard library."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd

# Length, diversity, oriented ray, tied coins, weight of c=L in common
# units, strict gradient, ordered masks, P and R as printed in the note.
ROWS = {
    "V5": (5, Q(15,31), (-2,1,0), [1,3,4,5], Q(19,3),
           (Q(14,3), Q(28,3), Q(145,3)), [0,1,3,7,8,12,14,15],
           [Q(215,3),Q(197,3),Q(221,3),Q(248,3),135,144,152,146],
           [Q(145,3),Q(142,3),Q(151,3),Q(163,3),80,84,87,86]),
    "V6": (6, Q(6,11), (-2,1,0), [1,3,4,5,6], 6,
           (7,14,88), [0,1,3,7,15,16,24,28,30,31],
           [123,117,125,134,144,189,199,208,216,210],
           [88,87,90,94,99,124,129,133,136,135]),
    "P5": (5, Q(1,3), (-3,1,0), [1,2,4,5], 11,
           (4,12,39), [0,1,3,7,8,12,14,15],
           [79,68,56,70,244,258,246,235],
           [39,38,36,40,94,98,96,95]),
    "P6": (6, Q(9,20), (-3,1,0), [1,2,4,5,6], Q(25,3),
           (Q(17,3),17,74), [0,1,3,7,15,16,24,28,30,31],
           [Q(i,3) for i in (392,359,323,365,410)]+[264,279,293,281,270],
           [74,73,71,75,80,124,129,133,131,130]),
    "S5": (5, Q(100,119), (-5,2,1), [1,3,5], Q(39,20),
           (Q(28,10),Q(-105,10),35), [0,1,3,4,6,7],
           [Q(84,5),Q(54,5),Q(84,5),Q(57,2),Q(69,2),Q(57,2)],
           [Q(161,4),Q(161,4),Q(171,4),50,Q(105,2),Q(105,2)]),
    "S6": (6, Q(72,83), (-5,2,1), [1,3,5], Q(23,12),
           (Q(22,4),Q(-85,4),70), [0,1,3,4,6,7],
           [33,27,33,39,45,39],
           [Q(i,8) for i in (645,645,665,685,705,705)])
}

PROMOTIONS = {
    ("V5", 8, 12): (375, 396, Q(".95")),
    ("V6", 16, 24): (685, 715, Q(".96")),
    ("V6", 24, 28): (586, 607, Q(".967")),
    ("P6", 16, 24): (760, 795, Q(".958")),
}


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def label(x):
    return 1 if x[2] > x[1] else -1


def inputs(L):
    return [(1,p,c) for c in range(1,L+1) for p in range(L+1) if p != c]


def mixed_rays(L):
    """Reproduce the six rows by exact balance at oriented intersections."""
    data = inputs(L)
    rays = set()
    for (_, p, c), (_, a, b) in combinations(data, 2):
        normal = (p*b-c*a, c-b, a-p)
        for sign in (-1, 1):
            rays.add(tuple(sign*t//gcd(*normal) for t in normal))
    found = set()
    for u in rays:
        if dot(u, (1,3,0)) < 0:
            continue
        tied = [x for x in data if dot(u,x) == 0]
        active = [x for x in data if dot(u,x) > 0]
        if not active or len(tied) < 3 or len({label(x) for x in tied}) < 2:
            continue
        top = sum(dot(u,x) for x in active if x[2] == L)
        other = sum(dot(u,x)*label(x) for x in active if x[2] < L)
        assert top or other, "unexpected persistent mixed fan"
        if top and other <= -top:
            found.add((L, Q(L*top, (L-1)*top-other), u))
    return found


def largest(table, ms):
    return max(table[m] for m in ms)


def smallest(table, ms):
    return min(table[m] for m in ms)


def check_row(name, promotions):
    L, eps, u, coins, multiplier, h0, masks, expected_P, expected_R = ROWS[name]
    family = name[0]
    data = inputs(L)
    tied = [x for x in data if dot(u,x) == 0]
    strict = [x for x in data if dot(u,x) > 0]
    assert [x[2] for x in tied] == coins
    assert multiplier == L/eps-(L-1)
    neg = 2 if family == "P" else 1
    assert [label(x) for x in tied] == [-1]*neg+[1]*(len(tied)-neg)
    full = (1 << len(tied))-1
    lower = [(1 << i)-1 for i in range(len(tied))]
    upper = sorted(full-m for m in lower)
    assert masks == lower+upper
    positives = sum(1 << j for j, x in enumerate(tied) if label(x) > 0)
    assert positives.bit_count() <= 5
    proper = [m for m in upper if m & positives != positives]
    assert all(m & (full ^ positives) == 0 for m in proper)

    def gradient(m):
        points = strict+[x for j, x in enumerate(tied) if m >> j & 1]
        return tuple(sum(Q(multiplier if x[2] == L else 1)*label(x)*x[i]
                         for x in points) for i in range(3))

    def W(x):
        return Q(x[2])-(Q(x[1],2) if family == "S" else 0)

    def Z(x):
        return Q(dot(tied[0],x))

    h = {m: gradient(m) for m in masks}
    assert h[0] == h0 and all(dot(u,g) == 0 for g in h.values())
    P = {m: Z(h[m]) for m in masks}
    R = {m: W(h[m]) for m in masks}
    T = {m: dot(tied[-1],h[m]) for m in masks}  # c_max=5 even at S6
    assert list(P.values()) == expected_P and list(R.values()) == expected_R
    for m, g in h.items():
        assert T[m] == P[m]+(max(coins)-1)*R[m]
        assert 0 < P[m] < T[m] < 1000
        assert all(0 < dot(x,g) == P[m]+(x[2]-1)*R[m] for x in tied)
        if family == "S":
            a, b = P[m]/6, 4*R[m]/5
        else:
            a = (P[m]-R[m])/(1+tied[0][1]**2)
            b = R[m]-a
        assert b > (L-1)*a > 0
        for basis in ((1,0,0), (0,1,0), (0,0,1)):
            assert dot(basis,g) == a*Z(basis)+b*W(basis)
        if m != full:
            assert P[m]*R[full] != R[m]*P[full]
    assert all(Z(x) > 0 and W(x) >= 0 for x in tied)

    # Section 2.
    gap = smallest(T,upper)/largest(T,upper)-largest(T,lower)/smallest(T,upper)
    assert gap > Q(".001")
    cap = {"S5": Q(".90"), "S6": Q(".94")}.get(name, Q(".80"))
    assert T[0]/smallest(T,upper) < cap-Q(".0011")
    assert largest(T,lower) < Q(".999")*smallest(T,upper)
    for x in tied:
        if label(x) > 0:
            values = [dot(x,h[m]) for m in upper]
            assert min(values)-cap*max(values) > 2

    # Section 3. Test every inclusion and the exceptional projections.
    for m in proper:
        for n in upper:
            if n <= m:
                continue
            assert n & m == m
            if n != full:
                assert P[n] > Q("1.001")*P[m] and R[n] >= R[m]
                assert P[m]*R[n] != P[n]*R[m]
            if family == "P" and not n & 2:
                assert P[n]+R[n] > Q("1.001")*(P[m]+R[m])
            diff = n ^ m
            if diff.bit_count() >= 2:
                if (name,m,n) in {("P5",8,15), ("P6",24,31)}:
                    assert tuple(a-b for a,b in zip(h[m],h[n])) == (1,3,-1)
                    assert all(dot(h[j],(1,3,-1)) > 0 for j in upper)
                    assert (diff & positives).bit_count() == 1
                else:
                    for j, x in enumerate(tied):
                        if diff >> j & 1 and label(x) > 0:
                            assert dot(h[m],x) < Q(".999")*dot(h[n],x)
            elif n in proper:
                key = (name,m,n)
                promotions.add(key)
                num, den, ceiling = PROMOTIONS[key]
                x = tied[diff.bit_length()-1]
                assert dot(h[m],x) == num and dot(h[n],x) == den
                assert Q(num,den) < ceiling-Q(".0011")
                for i in proper:
                    if i < n:
                        continue
                    for j in upper:
                        if j < i or (i ^ j).bit_count() > 1:
                            continue
                        for v in tied:
                            if label(v) > 0:
                                assert dot(h[i],v)-ceiling*dot(h[j],v) > Q("1.9")
        assert 2*R[m] > Q(".001")*(P[m]+R[m])
    for m in proper+[0]:
        assert all(W(x)*P[m] < Z(x)*R[m] for x in strict)
        for j, x in enumerate(tied):
            if m and label(x) > 0 and not m >> j & 1:
                assert W(x)*P[m] < Z(x)*R[m]
    assert all(R[n]*P[0] < R[0]*P[n] for n in upper)

    # Section 4. Prefix transitions and the return comparison.
    candidates = {"P": {(1,0),(3,0),(3,1),(7,0)}}.get(family, {(1,0)})
    bw, bt = {"P": (3,38), "S": (1,6), "V": (1,11)}[family]
    b = 4 if family == "P" else 3
    J = {m: P[m]-b*R[m] for m in masks}
    actual = set()
    for m, n in combinations(lower,2):
        assert J[n] < J[m] < 0
        if R[n] < R[m]:
            assert P[n]/P[m] < R[n]/R[m]
        if T[n] < T[m]:
            actual.add((n,m))
            assert T[m]-T[n] <= bt and R[m]-R[n] <= bw
            assert T[n]/T[m] >= (Q(".85") if family == "P" else Q(".96"))
            assert (n,m,name) == (7,0,"P5") or n != lower[-1]
    assert actual == candidates
    assert smallest(R,upper) > largest(R,lower)
    assert smallest(P,upper) > largest(P,lower)
    assert Q(".69")*(smallest(R,upper)-Q("1.001")*largest(R,lower)) > bw
    assert Q(".69")*(smallest(T,upper)-Q("1.001")*largest(T,lower)) > bt
    assert largest(J,upper) < Q("1.001")*smallest(J,lower)
    assert P[0]/P[full] < (Q(".85") if name == "S6" else Q(".599"))
    if family == "P":
        assert all((P[m]+R[m])/(P[full]+R[full]) < Q(".55") for m in lower)
    if name == "S6":
        assert P[3]+2*R[3] == Q("199.25")
        assert P[full]+2*R[full] == Q("215.25")
        assert P[3]+2*R[3] > Q(".8601")*(P[full]+2*R[full])
        assert P[0] == 33 and P[1] == 27 and P[full] == 39
    print(name, "eps", eps, "cmax", max(coins), "masks", len(masks),
          "threshold gap", gap, "prefix entries", sorted(actual))
    return len(masks)*len(tied)


def global_bounds():
    err = Q(1,10**12)
    ratio = Q(".97")
    D = 1-Q(1,10**9)*(1+ratio)-err
    assert D > Q(".999999") > ratio**2
    assert 2*ratio*err/D < Q(1,10**8)
    assert 1-2000*Q(1,10**6) > Q(".99")  # Bernoulli
    assert 2000*Q(".99") > 1000
    assert 5*2000*Q(1,10**8) < Q(".001")
    assert 2*Q(".85")-1-err > Q(".69")
    lo, hi = Q(".8299"), Q(".8601")
    assert (33-39*lo)/lo**2 < 1
    assert (1+27-39*lo)/hi**2 < -5
    assert (-5+33-39*lo)/hi**2 < -5
    delta = Q(".001")
    for M, qmax in ((5,Q(".60")), (2,Q(".83"))):
        assert M*(1+delta)**6*qmax**4 < (1-delta)**2
        assert Q(1,10**10) < delta/(2*256*6**2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert mixed_rays(5) | mixed_rays(6) == {row[:3] for row in ROWS.values()}
    global_bounds()
    promotions = set()
    count = sum(check_row(name, promotions) for name in ROWS)
    assert promotions == set(PROMOTIONS)
    print("PASS", len(ROWS), "mixed fans,", count, "mask/input projections")
