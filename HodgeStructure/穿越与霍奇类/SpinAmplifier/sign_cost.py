"""A binary quadratic projection with exact support seven in codimensions five and six."""
from collections import Counter

def mul(a, b):
    """F4 in the order 0,1,w,1+w with w^2=1+w."""
    u, v, s, t = a & 1, a >> 1, b & 1, b >> 1
    return (u*s ^ v*t) + 2*(u*t ^ v*s ^ v*t)

def bar(a):
    return mul(a, a)

def tr(a):
    return a ^ bar(a)

def norm(a):
    return mul(a, bar(a))

def forms(x,y,z,a):
    return [norm(x),norm(y)] + [
        norm(z ^ mul(i,x) ^ mul(bar(i),y)) ^
        tr(mul(mul(a,x),y) ^ mul(mul(mul(2,bar(i)),x),bar(y)))
        for i in range(4)]


def five(x,y,t):
    a,b,c,d = x&1, x>>1, y&1, y>>1
    h = [norm(x), norm(y), norm(x^y^t), norm(x^mul(2,y)^mul(3,t)),
         a ^ b*c ^ a*d ^ b*d ^ t ^ a*t]
    return h + [sum(h)%2]


def degree(table):
    table = list(table)
    for k in range(len(table).bit_length()-1):
        for i in range(len(table)):
            if i >> k & 1:
                table[i] ^= table[i ^ (1 << k)]
    return max(i.bit_count() for i, v in enumerate(table) if v)

def weights(T):
    assert all(t in (0,1) for row in T for t in row)
    assert sum(T[0]) == 0
    assert all(sum(t) == 4 for t in T[1:])
    assert all(degree(col) <= 2 for col in zip(*T))
    return tuple(sorted(sum(c) for c in zip(*T)))

def check():
    W = [(36,36,36,48,48,48), (36,40,40,40,48,48)]
    A,B=(16,16,20,24,24,24), (16,20,20,20,24,24)
    counts=[Counter({A:54,B:9}), Counter({A:9,B:54})]
    for a in [0,1]:
        T = [forms(i & 3, (i >> 2) & 3, i >> 4, a) for i in range(64)]
        assert weights(T) == W[a]
        assert Counter(tuple(sorted(sum(c) for c in zip(*[row for j,row in enumerate(T)
                       if (j & i).bit_count()%2==0]))) for i in range(1,64)) == counts[a]
    U=[five(i & 3, (i >> 2) & 3, i >> 4) for i in range(32)]
    assert weights(U) == (12,16,24,24,24,24)
    assert Counter((sum(row[:4]), row[4]) for row in U) == Counter({
        (0,0):1, (2,1):6, (3,0):6, (3,1):10, (4,0):9})
    print("115-116 PASS. Two six-dimensional types and a nonextending restriction target.")

if __name__=='__main__':
    check()
