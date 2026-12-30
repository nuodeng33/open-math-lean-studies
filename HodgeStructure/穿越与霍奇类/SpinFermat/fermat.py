"""Integer checks for the degree-two Fermat surface. Requires only Python 3."""
from itertools import product, combinations
from math import factorial


lines = list(product(range(3), range(6)))
conics = list(product(range(3), range(6)))


def ll(x,y):
    j,k = x
    m,n = y
    if j == m:
        return -2 if k == n else 1
    return int((k+n)%2 == 1)


def cc(x,y):
    j,r=x
    k,s=y
    if j==k:
        if r==s:
            return -2
        return 2 + 2*int((r-s)%2 == 0)
    if (j+1)%3 != k:
        return cc(y,x)
    same = (r-s)%3 == 0
    return int(r%2 == 0) + 3*int(same == (r%2 == 0))


def pairing(i,j):
    if i>j:
        return pairing(j,i)
    if i >= 18:
        return cc(conics[i-18],conics[j-18])-2
    if j >= 18:
        return 0
    return 4*ll(lines[i],lines[j])-2


def det(ids):
    """Bareiss for negative semidefinite Gram matrices."""
    G = [[pairing(i,j) for i in ids] for j in ids]
    n = len(G)
    last = 1
    for k in range(n-1):
        pivot = G[k][k]
        if not pivot:
            return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                x = pivot*G[i][j]-G[i][k]*G[k][j]
                assert x % last == 0
                G[i][j] = x // last
        last = pivot
    return G[-1][-1]


def main():
    ids=[]
    for j in range(36):
        if det(ids+[j]):
            ids.append(j)
    print("order: X0..X5, Y0..Y5, Z0..Z5, QX0..QX5, QY0..QY5, QZ0..QZ5")
    print("pivots:",ids)
    print("det:",det(ids))


if __name__ == "__main__":
    main()
