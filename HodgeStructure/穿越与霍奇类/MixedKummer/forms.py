"""Check the three, four and five raw exterior identities.
Only integer arithmetic is used. See the text for the changes of basis.
"""
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict
import sys


def sign(a, b):
    parity = 0
    while a:
        i = a & -a
        parity += (b & (i-1)).bit_count()
        a -= i
    return (-1) ** parity


def mul(x, y):
    total = defaultdict(int)
    for a, u in x.items():
        for b, v in y.items():
            if a & b == 0:
                total[a+b] += sign(a, b)*u*v
    return {a: u for a, u in total.items() if u}


def scalar(x, y, n):
    mask = (1 << (4*n))-1
    return sum(u*y.get(mask ^ a, 0)*sign(a, mask ^ a) for a, u in x.items())


E, G = (0, 1), (2, 3)
BASIS = tuple(combinations(range(4), 2))


@lru_cache(None)
def one(v, i):
    return {1 << (4*j+i): c for j, c in enumerate(v) if c}


@lru_cache(None)
def two(v, e):
    i, j = e
    return mul(one(v, i), one(v, j))


@lru_cache(None)
def pair(i, j):
    return scalar(two((1,), i), two((1,), j), 1)


def mixed(v, w, d):
    total = defaultdict(int)
    for x, y in ((v, w), (w, v)):
        for i, j, c in ((0, 1, 1), (2, 3, d)):
            for a, u in mul(one(x, i), one(y, j)).items():
                total[a] += c*u
    return dict(total)


def tensor_table(rows, divisors):
    n = len(rows[0])
    cut = {0: 1}
    for d in divisors:
        cut = mul(cut, d)
    mid = len(rows)//2

    def partial(rs):
        vals = {}
        for labels in product(BASIS, repeat=len(rs)):
            x = {0: 1}
            for row, e in zip(rs, labels):
                x = mul(x, two(row, e))
            vals[labels] = x
        return vals
    left = {a: mul(x, cut) for a, x in partial(rows[:mid]).items()}
    right = partial(rows[mid:])
    return {a+b: scalar(x, y, n)
            for a, x in left.items() for b, y in right.items()}


def permutation_sign(p):
    return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])


def check(d):
    b, a, c = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    L3 = tensor_table([(1, 0), (-1, 1), (0, 1)],
                      [mixed((1, 0), (0, 1), d)])
    L4 = tensor_table([b, (-1, 1, 1), a, c], [mixed(b, a, d), mixed(a, c, d)])
    M5 = tensor_table([b, (1, 1, 0), (1, 0, 1), a, c], [mixed(a, c, d)])
    b, r, a, c = (tuple(int(i == j) for j in range(4)) for i in range(4))
    L5 = tensor_table([b, r, (-1, -1, 1, 1), a, c],
                      [mixed(b, a, d), mixed(r, c, d), mixed(a, c, d)])
    for R in (L3, L4, L5):
        for lab, val in R.items():
            def p(i, j):
                return pair(lab[i-1], lab[j-1])
            def h(i):
                return pair(lab[i-1], E) + d*pair(lab[i-1], G)

            if R is L3:
                rhs = p(1,2)*h(3)-p(1,3)*h(2)+p(2,3)*h(1)
            elif R is L4:
                rhs = d*(p(1,2)*p(3,4)+p(1,3)*p(2,4)-p(1,4)*p(2,3))
                rhs += (-p(1,2)*h(4)+p(1,4)*h(2)-p(2,4)*h(1))*h(3)
            else:
                val -= d*M5[lab]
                E2 = sum(permutation_sign(x)*p(x[0],4)*p(x[1],5)*h(x[2])
                         for x in permutations((1,2,3)))
                R1 = (-h(1)*p(2,3)+p(1,2)*h(3)-p(1,3)*h(2))*h(4)*h(5)
                R2 = (-p(1,2)*p(3,4)*h(5)-p(1,2)*p(3,5)*h(4)
                      +p(1,3)*h(2)*p(4,5)+p(1,4)*p(2,3)*h(5)
                      +p(1,5)*p(2,3)*h(4))
                rhs = -d*E2 + R1 + d*R2
            if val != rhs:
                raise ValueError((lab, val, rhs))
    u, v, w, z = (0,2), (0,3), (1,3), (1,2)
    det = M5[u,v,E,w,z]-d*M5[u,v,G,w,z]
    if det != -d:
        raise ValueError(("volume",det))
    print("d",d,"verified",len(L3),len(L4),len(L5),"volume",det)


if __name__ == "__main__":
    for arg in sys.argv[1:] or [1,2,3]:
        check(int(arg))
