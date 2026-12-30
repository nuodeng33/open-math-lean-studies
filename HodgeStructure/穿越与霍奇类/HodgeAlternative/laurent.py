"""Compare every weight and every cohomological degree by two independent recurrences.

The symbols (-i, -i), (0, i), (i, j) encode the unit, the point, and
a contracted pair of degree-two variables.  The last pair is ordered i <= j.
No packages required.
"""
from fractions import Fraction as Q
from math import comb
from collections import defaultdict
from sys import argv

N = int(argv[1]) if len(argv) > 1 else 8


def unit(i):
    return (-i, -i)


def point(i):
    return (0, i)


def pair(i,j):
    return (i,j) if i <= j else (j,i)


def letters(i, j):
    if i < 0:
        return (("U", -i),)
    if i == 0:
        return (("P", j),)
    return (("X", i), ("X", j))


def cut_join(word):
    """Apply the divisor class in a basis of orthogonal-invariant monomials."""
    ends = [(k,a,t,m) for k,v in enumerate(word)
            for a,(t,m) in enumerate(letters(*v))]
    for index, (k,a,t,m) in enumerate(ends):
        other = word[k][1-a]
        rest = word[:k] + word[k+1:]
        for i in range(1,m):
            j = m-i
            if t == "U":
                yield -m, rest + (unit(i),point(j))
                yield Q(-m,2), rest + (pair(i,j),)
            if t == "P":
                yield Q(-m,2), rest + (point(i),point(j))
            if t == "X":
                yield -m, rest + (pair(i,other),point(j))
        for l,b,u,n in ends[index+1:]:
            residue = tuple(v for r,v in enumerate(word) if r != k and r != l)
            if t == "U" or u == "U":
                v = u if t == "U" else t
                if v == "U":
                    item = unit(m+n)
                elif v == "P":
                    item = point(m+n)
                else:
                    item = pair(m+n, other if t == "X" else word[l][1-b])
                yield m*n, residue + (item,)
            elif t == u == "X":
                if k == l:
                    yield 22*m*n, residue + (point(m+n),)
                else:
                    yield m*n, residue + (point(m+n),pair(other,word[l][1-b]))


def exponential(n, terms):
    result = [{():Q(1)}] + [defaultdict(Q) for _ in range(n)]
    for w in range(1,n+1):
        for item, d, c in terms:
            if d <= w and c:
                for word, v in result[w-d].items():
                    result[w][tuple(sorted(word+item))] += v*c*d/w
    return {word:v for word,v in result[n].items() if v}


def left(n):
    initial = [term for i in range(1,n+1)
               for term in (((unit(i),), i, Q(1,i*i)), ((point(i),), i, Q(1)))]
    series = [exponential(n, initial)]
    for step in range(1,2*n+2):
        row = defaultdict(Q)
        for word,v in series[-1].items():
            for coefficient, target in cut_join(word):
                row[tuple(sorted(target))] += v*coefficient/step
        series.append({key:v for key,v in row.items() if v})
    assert series[-1] == {}
    return series


def right(n,s):
    a = s*(s+1)
    L = [0]+[comb((1+s)*i-1,i-1) for i in range(1,n+1)]
    terms = []
    for i in range(1,n+1):
        terms += [((unit(i),), i, Q(L[i],i*i)),
                  ((point(i),),i,Q((1-(n-1)*a)*L[i]))]
        for j in range(1,n+1-i):
            B = Q(-a*L[i]*L[j], i+j)
            terms += [((pair(i,j),), i+j, B/2),
                      ((unit(i),point(j)),i+j,-B*j/i)]
    return exponential(n, terms)


count = 0
for n in range(1,N+1):
    coefficients = left(n)
    support = set().union(*(set(c) for c in coefficients))
    for s in range(2*n+1):
        l = {w:sum(c.get(w,0)*s**j for j,c in enumerate(coefficients)) for w in support}
        r = right(n,s)
        assert {w:v for w,v in l.items() if v} == r, (n,s)
    count += len(support)
    print(n, len(support), "polynomials OK")
print("total",count)
