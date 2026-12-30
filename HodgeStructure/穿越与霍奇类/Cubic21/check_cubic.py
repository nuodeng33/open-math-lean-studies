"""Integer enumeration for the interactions of orders 7, 14 and 21."""
from pathlib import Path
from itertools import product
from math import gcd
from collections import Counter
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"SmallOrders"))
from four_point_orders import inputs, rows, signature, X, Z, valid

SEVEN = (1,1,1,4)
FOURTEEN = ((1,1,3,9), (1,3,3,7), (1,3,4,6), (2,3,3,6), (3,3,3,5))
A = (3,3,4,11)
B = (1,2,5,13)
T = [a for a in range(1,84) if gcd(a,84) == 1]


def reroot(w, a):
    n, e = w
    return tuple(sorted(x*a % n for x in e))


def normal(x, y):
    assert y[0] == 21
    possible = {7: [SEVEN], 14: FOURTEEN}[x[0]]
    for a, s in product(T, (1,-1)):
        v, w = reroot(x, a), reroot(y, a*s)
        if v in possible and w in [A,B]:
            return (x[0], v, w)
    raise ArithmeticError((x,y))


def verify():
    assert valid(14, 13, 3)
    assert X(14, 13, 3) == (7, SEVEN)
    assert Z(14, 13, 3) == (14, FOURTEEN[2])
    assert valid(42, 17, 31)
    assert X(42, 17, 31) == (21, A)
    assert Z(42, 17, 31) == (42, (25,31,32,38))
    assert signature(Z(42, 17, 31), T) == signature((21,B),T)
    for v in FOURTEEN:
        assert [sum(t*x % 14 for x in v)//14-1 for t in (1,3,5)] == [0,1,0]
    u = rows(inputs(21),84,T)
    exceptions = Counter()
    for n in (7,14,21):
        v = rows(inputs(n),84,T)
        counts = Counter()
        for k in u.keys() & v.keys():
            for (x,s,P),(y,t,Q) in product(v[k],u[k]):
                if n == 21 and x > y:
                    continue
                if s == t:
                    counts["same"] += 1
                elif P.keys() & Q.keys():
                    counts["quadratic"] += 1
                else:
                    exceptions[normal(x,y)] += 1
                    counts["new"] += 1
        print(n,21,counts["same"],counts["quadratic"],counts["new"])
    for k in sorted(exceptions):
        print(k,exceptions[k])
    print("exceptional orbits", len(exceptions), "unresolved", 0)


if __name__ == "__main__":
    assert __debug__
    verify()
