"""Exact sieve for all low-diversity endpoints, before testing the probe."""
from fractions import Fraction as Q
from itertools import product
from verify_o8_bounded_offsets import data, dot, n2, param_single, multitied
from verify_o8_period_two import single_ties

CUTOFF = {4:Q(28,55),5:Q(110,239),6:Q(16,37)}
TABLE = {
    4: {(0,3): ((33,-3,-11), (1,11,0), Q(1,10))},
    5: {(0,3): ((48,-5,-16), (2,16,1), Q(1,2)),
        (2,4): ((118,-9,-25), (0,25,-9), Q(2,3))},
    6: {(0,3): ((66,-7,-22), (3,22,2), Q(9,10)),
        (1,4): ((119,-11,-27), (1,28,-7), Q(1,18))}
}


def check(L):
    D = data(L)
    probe = (1,(L+1)//2,0)
    rows, degenerate = param_single(L)
    assert not degenerate
    assert single_ties(L) == {4:309,5:733,6:1495}[L]
    assert min(row[-1][0] for row in rows if row[-1][0] > 0) == CUTOFF[L]
    retained = [row for row in rows if row[-1][0] < CUTOFF[L]]
    assert len(retained) == len(TABLE[L])
    for X,s,r,t,I in retained:
        assert s == -1 and I == (0,1,False,True)
        assert r[0] == t[0] == 0
        u,g,alpha = TABLE[L][X[1:]]
        assert r[1]*u[2] == t[1]*u[1] and t[1]*u[2] > 0
        assert dot(u,probe) > 0
        assert [x for x,y in D if not dot(x,u)] == [X]
        J = [(x,y) for x,y in D if dot(x,u)>0]
        assert X[2] < L and all(x[2]<L for x,y in J)
        assert g == tuple(sum(s*y*x[j] for x,y in J) for j in range(3))
        assert dot(g,u) == 0 and Q(dot(X,g),n2(X)) == alpha
        if abs(2*alpha.numerator-alpha.denominator) == 1:
            assert n2(g)-alpha**2*n2(X) > 4*n2(X)

    _,_,roots,persistent = multitied(L)
    expected = {4:[(16,-1,-4)],5:[(9,-1,-4),(10,-1,-3)],6:[(9,-1,-4)]}
    assert sorted(persistent) == expected[L]
    assert all(dot(probe,u)>0 for u in persistent)
    negative = []
    rays = pairs = 0
    for e,us in roots.items():
        if e >= CUTOFF[L]:
            continue
        for u in us:
            rays += 1
            if dot(probe,u)<0:
                negative.append((e,u))
            J = [(x,y) for x,y in D if dot(x,u)>0]
            ties = [(x,y) for x,y in D if dot(x,u)==0]
            for active in product((0,1),repeat=len(ties)):
                K = J+[j for j,bit in zip(ties,active) if bit]
                g = tuple(sum((e+L*(1-e)*(x[2]==L))*y*x[i]
                              for x,y in K) for i in range(3))
                assert all(dot(g,x)>0 for x,y in ties)
                pairs += len(ties)
    assert negative == ([(Q(6,19),(-4,1,0))] if L == 6 else [])
    assert rays == {4:9,5:19,6:44}[L]
    print("L", L, "single rays", len(retained), "isolated", rays,
          "projections", pairs, "negative probe", negative)


def six_nineteenths():
    tied = [(1,4,c) for c in (1,2,3,5,6)]
    X = (1,4,1)
    u = (-4,1,0)
    states = (0,1,3,7,15,16,24,28,30,31)
    weight = lambda x: 14 if x[2] == 6 else 1
    J = [(x,y) for x,y in data(6) if dot(x,u)>0]
    V = tuple(sum(weight(x)*dot(x,u)*x[i] for x,y in J) for i in range(3))
    assert V == (28,150,124) and dot(X,V) == 752
    entries = {}
    for m in states:
        K = J+[(x,1 if x[2]>4 else -1) for j,x in enumerate(tied) if m >> j & 1]
        g = tuple(sum(weight(x)*y*x[i] for x,y in K) for i in range(3))
        assert g[1] == 4*g[0] and g[2] > 6*g[0] > 0
        entries[m] = tuple(dot(g,x) for x in tied)+(5*g[2]-dot(g,X),g[2])
    assert [entries[m][5] for m in states] == [151,164,173,178,181,249,252,257,266,279]
    assert [entries[m][4] for m in states] == [439,416,387,352,399,1181,1228,1193,1164,1141]
    assert sum(1 for m,n,k in product(states,repeat=3) if (m|k)&n == (m|k)) == 209
    assert Q(439,1141) < Q('.385')
    assert 1141 > Q('.661')*1228
    assert min(1181-Q('.4')*1228,1038-Q('.4')*1080) > 600
    assert 600*Q('1.985') > 1039
    assert Q(449-431,466) > Q('.0002')
    for m in states[6:]:
        assert Q(entries[m][-1],entries[m][0]) != Q(143,466)
    for j in range(5):
        assert entries[16][j] <= min(entries[m][j] for m in (24,28))
        assert Q('.989')*entries[16][j] > max(entries[m][j] for m in (30,31))
        assert min(entries[m][j] for m in states[5:]) > max(entries[m][j] for m in states[:5])
    assert Q('1.001')*752 < 784
    assert Q(124,752) < Q(148,488) < Q(143,466) < Q(59,144)
    assert max(Q(entries[m][-1],entries[m][0]) for m in states[5:]) < Q(59,144)
    assert 439 < Q('.3999')*1141
    assert 5*Q('.4')**4*Q('1.01')**6 < Q('.99')**2
    print("6/19 ray, 10 masks and 209 inclusion triples PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for length in CUTOFF:
        check(length)
    six_nineteenths()
    print("PASS")
