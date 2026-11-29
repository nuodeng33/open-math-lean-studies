"""Independent modular check using scalar evaluations and finite differences modulo p².

Degree in the evaluation variable is at most 32. Nodes 0 through 32 are
distinct modulo 101. Their Vandermonde converts coefficient derivatives to
sample derivatives. All modular inverses are of proven nonzero residues.
"""

from math import prod

P = 101
POINT = (3,4,5,8,3,6,8,8,5,2,5,7,5,8,1,7,5,6,4,2,1,6,5,4,2,6,2,6,4,5,6,1,6,5)
COLUMNS = tuple(k for k in range(34) if k != 29)


def sample(p, x, m):
    x2 = x*x % m
    q4 = (x2 + p[0]*x)*x2 % m
    q8 = (q4 + p[1]*x+p[2]*x2)*(q4+p[3]*x+p[4]*x2) % m
    q12 = (q8+p[5]*x+p[6]*x2+p[7]*q4)*(q4+p[8]*x+p[9]*x2) % m
    q20 = (q12+p[10]*x+p[11]*x2+p[12]*q4+p[13]*q8)*(q8+p[14]*x+p[15]*x2+p[16]*q4) % m
    q32 = (q20+p[17]*x+p[18]*x2+p[19]*q4+p[20]*q8+p[21]*q12)*(q12+p[22]*x+p[23]*x2+p[24]*q4+p[25]*q8) % m
    return sum(a*b for a, b in zip(p[26:], (1,x,x2,q4,q8,q12,q20,q32))) % m


def matrix():
    out = []
    for x in range(33):
        y = sample(POINT, x, P*P)
        row = []
        for c in COLUMNS:
            z = list(POINT)
            z[c] += P
            diff = (sample(z, x, P*P) - y) % (P*P)
            assert diff % P == 0
            row.append(diff // P)
        out.append(row)
    return out


def inverse(matrix):
    n = len(matrix)
    rows = [r.copy() + [int(i == j) for j in range(n)] for i,r in enumerate(matrix)]
    det = 1
    for c in range(n):
        pivot = next(i for i in range(c,n) if rows[i][c])
        if c != pivot:
            rows[c], rows[pivot] = rows[pivot], rows[c]
            det *= -1
        k = rows[c][c]
        det = det*k % P
        rows[c] = [z*pow(k,-1,P) % P for z in rows[c]]
        for i in range(n):
            if i != c and rows[i][c]:
                k = rows[i][c]
                rows[i] = [(z-k*w) % P for z,w in zip(rows[i], rows[c])]
    return [r[n:] for r in rows], det


if __name__ == '__main__':
    a = matrix()
    b, det = inverse(a)
    assert all(sum(a[i][k]*b[k][j] for k in range(33)) % P == (i == j)
               for i in range(33) for j in range(33))
    vdet = prod(j-i for j in range(33) for i in range(j)) % P
    print('sample minor',det,'Vandermonde determinant',vdet,'coefficient minor',det*pow(vdet,-1,P)%P)
    assert det*pow(vdet,-1,P) % P == 53
