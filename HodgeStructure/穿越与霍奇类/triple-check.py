"""A vertical tangent at a double point of a symmetric plane sextic.
Exact reduction modulo 1009 of the two discriminant tests.
No external packages. Run with asserts on.
"""
if not __debug__:
    raise SystemExit("Use a regular Python interpreter.")
p = 1009
assert all(p % i for i in range(2, 32))


def det(a):
    a = [[t % p for t in r] for r in a]
    n, d = len(a), 1
    for i in range(n):
        for j in range(i, n):
            if a[j][i]:
                break
        else:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            d = -d
        d = (d*a[i][i]) % p
        v = pow(a[i][i], -1, p)
        for h in range(i+1, n):
            m = v*a[h][i] % p
            for k in range(i, n):
                a[h][k] = (a[h][k]-m*a[i][k]) % p
    return d


def interp(values):
    size = len(values)
    out = [0]*size
    base = [1]
    for j, v in enumerate(values):
        value = sum(a*pow(j, i, p) for i, a in enumerate(out))
        delta = (v-value)*pow(sum(a*pow(j, i, p) for i, a in enumerate(base)), -1, p)
        for i, a in enumerate(base):
            out[i] = (out[i]+delta*a) % p
        base = [(b-j*c) % p for b, c in zip([0]+base, base+[0])]
    return out


def trim(a):
    a = a[:]
    while a and not a[-1]:
        a.pop()
    return a


def deriv(a):
    return [(i*z) % p for i,z in enumerate(a) if i]


def gcd(a, b):
    a, b = trim(a), trim(b)
    while b:
        while len(a) >= len(b):
            v = a[-1]*pow(b[-1], -1, p)
            for i in range(1, len(b)+1):
                a[-i] = (a[-i]-v*b[-i]) % p
            a = trim(a)
        a, b = b, a
    return [(z*pow(a[-1], -1, p)) % p for z in a]


def disc(a):
    n = len(a)-1
    assert a[-1]
    syl = [[0]*j+f[::-1]+[0]*(2*n-1-j-len(f))
           for f,l in ((a,n-1), (deriv(a),n)) for j in range(l)]
    return (-1)**(n*(n-1)//2)*det(syl)*pow(a[-1], -1, p) % p

# Second computation over Z. Polynomials are in increasing degree.
def plus(a, b, s=1):
    v = a[:] + [0]*max(0, len(b)-len(a))
    for i,c in enumerate(b):
        v[i] += s*c
    return trim(v)


def times(a,b):
    if not a or not b:
        return []
    out = [0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):
            out[i+j] += c*d
    return trim(out)


def exact_det(a):
    vals = {0:[1]}
    for row in a:
        nxt = {}
        for mask,h in vals.items():
            for i,e in enumerate(row):
                if not e or mask & (1<<i):
                    continue
                u = mask | (1<<i)
                nxt[u] = plus(nxt.get(u,[]), times(h,e), (-1)**((mask>>i).bit_count()))
        vals = nxt
    return vals.get((1<<len(a))-1,[])


def exact_disc(a):
    n = len(a)-1
    assert len(a[n])==1 and a[n][0]
    b = [[j*y for y in f] for j,f in enumerate(a) if j]
    mat = [[[]]*j + f[::-1] + [[]]*(2*n-1-j-len(f))
           for f,l in ((a,n-1), (b,n)) for j in range(l)]
    res = exact_det(mat)
    assert all(z%a[n][0]==0 for z in res)
    return [z//a[n][0]*(-1)**(n*(n-1)//2) for z in res]


def integer_check(A,B,C,r):
    from itertools import permutations
    # Store x^i y^j as z^(i+7j).
    def pack(i,j):
        return trim([C[i][j],A[i][j],0,0,0,0,0,B[i][j]])
    u = []
    for perm in permutations(range(6)):
        s = sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
        term = [(-1)**s]
        for i,j in enumerate(perm):
            term = times(term,pack(i,j))
        u = plus(u,term)
    m = 5 if r==28 else 6
    a = [trim(u[7*j:7*j+7]) for j in range(m+1)]
    assert len(u) == 7*m+1
    assert all(len(f)<=7-j for j,f in enumerate(a))
    assert a[0][0]==0 and a[0][1]==0 and a[1][0]==0 and a[1][1]!=0
    assert a[2][0]==0 and a[3][0]!=0
    D = exact_disc(a)
    assert len(D)==r+1 and D[:3]==[0,0,0] and D[3]!=0
    print("integer determinant check", r, "leading =", D[-1], "cubic =", D[3])
    return D



A = [[0,0,1,0,0,0],
     [0,3,1,-4,2,5],
     [1,1,-7,3,1,-1],
     [0,-4,3,2,4,2],
     [0,2,1,4,-1,3],
     [0,5,-1,2,3,0]]
C = [[0]*6 for i in range(6)]
C[1][2] = C[2][1] = 1
for j in (3,4,5):
    C[j][j] = 1


def check(r):
    B = [[0]*6 for i in range(6)]
    B[0][1] = B[1][0] = 1
    for j in (2,3,4,5):
        B[j][j] = 0 if r == 28 and j == 5 else j-1
    m = 5 if r == 28 else 6

    def value(x, y, z=1):
        return det([[x*A[i][j]+y*B[i][j]+z*C[i][j]
                     for j in range(6)] for i in range(6)])

    top = trim(interp([value(1,y,0) for y in range(7)]))
    assert len(top) == (5 if r==28 else 7) and gcd(top,deriv(top)) == [1]
    a = [trim(interp([value(x,y) for y in range(7)])) for x in range(33)]
    assert all(len(f)==m+1 and f[-1]==a[0][-1] for f in a)
    assert a[0][:3] == [0,0,0] and a[0][3]
    assert gcd(a[0][3:],deriv(a[0][3:])) == [1]
    assert interp([a[x][1] for x in range(7)])[1]
    D = trim(interp([disc(f) for f in a]))
    assert len(D)==r+1 and D[:3]==[0,0,0] and D[3]
    assert gcd(D[3:],deriv(D[3:])) == [1]
    assert [z%p for z in integer_check(A,B,C,r)] == D
    print(r, "top", top, "D/x^3", D[3:])


if __name__ == "__main__":
    check(28)
    check(30)
