"""Integral check for the seventh-slot alternating tensor with denominator eight.
Coordinates 1..5 are n_i and 6..10 are v_i. Standard library only.
"""
from itertools import permutations, combinations, product
from collections import defaultdict, Counter


def parity(p):
    return (-1)**sum(x > y for i,x in enumerate(p) for y in p[i+1:])


def alternate(p):
    return {tuple(p[i] for i in s):parity(s) for s in permutations(range(len(p)))}


def edges(slots, size):
    if size == 0:
        yield ()
        return
    for i,j in combinations(slots,2):
        for rest in edges(tuple(k for k in slots if k>i and k!=j),size-1):
            yield ((i,j),)+rest


def lay(n, size, edge, rest, sign=lambda M:1):
    data = defaultdict(int)
    for M in edges(tuple(range(n)),size):
        take = [i for pair in M for i in pair]
        left = tuple(i for i in range(n) if i not in take)
        basic = sign(M)
        for es in product(edge.items(),repeat=size):
            word = [0]*n
            f = basic
            for (i,j),((a,b),x) in zip(M,es):
                word[i],word[j]=a,b
                f *= x
            if f%4 == 0:
                continue
            for R,y in rest.items():
                for i,b in zip(left,R):
                    word[i]=b
                data[tuple(word)]+=f*y
    return data


def add(acc, q, mult=1):
    for m,v in q.items():
        acc[m]+=mult*v

def verify(d):
    # t_i=n_i+2 G_ij v_j; the first four coordinates use U+U.
    mates = [(2,2),(1,2),(4,2),(3,2),(5,-4*d)]
    D = {}
    C = defaultdict(int)
    for i,(j,k) in enumerate(mates,1):
        D[5+i,i]=D[i,5+i]=1
        D[i+5,j+5]=k
    for triples in product(*[[(i,1),(j+5,k)] for i,(j,k) in enumerate(mates,1)]):
        w = tuple(i for i,k in triples)
        m = 1
        for i,k in triples:m *= k
        if m%8:
            add(C,alternate(w),m)
    Omega = alternate((1,2,5))|alternate((3,4,5))
    U = alternate((6,7))|alternate((8,9))
    # work mod 8
    X = defaultdict(int)
    add(X,lay(7,1,U,C,lambda M:(-1)**(sum(M[0])+1)),2)
    add(C,alternate((1,2,3,4,5)),-1)
    add(C,lay(5,1,D,Omega),-2)
    assert all(k%4==0 for k in C.values())
    C = {w:1 for w,k in C.items() if k%8}
    add(X,lay(7,1,D,C),4)
    add(X,lay(7,2,D,Omega,lambda M:-1 if M[0][0]<M[1][0]<M[0][1]<M[1][1] else 1),-2)
    add(X,lay(7,3,D,{(5,):1}),4)
    print('d parity',d,'entries',len(X),'residues',Counter(k%8 for k in X.values()))
    assert all(k%8==0 for k in X.values())


if __name__ == "__main__":
    for d in range(2):
        verify(d)
