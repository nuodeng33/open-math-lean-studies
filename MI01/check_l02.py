"""Exact checks for L02.  These are separate algebraic tests, not an extremizer."""
from fractions import Fraction as F
from math import comb


def mat(m, n, f):
    return [[F(f(i, j)) for j in range(n)] for i in range(m)]


def eye(n):
    return mat(n, n, lambda i, j: i == j)


def diag(*entries):
    return mat(len(entries), len(entries), lambda i, j: entries[i] if i == j else 0)


def transpose(a):
    return [list(row) for row in zip(*a)]


def mul(a, b):
    assert len(a[0]) == len(b)
    return mat(len(a), len(b[0]), lambda i, j:
               sum(a[i][k]*b[k][j] for k in range(len(b))))


def scale(a, c):
    return [[c*x for x in row] for row in a]


def add(a, b):
    assert (len(a), len(a[0])) == (len(b), len(b[0]))
    return mat(len(a), len(a[0]), lambda i, j: a[i][j]+b[i][j])


def power(a, k):
    out = eye(len(a))
    for _ in range(k):
        out = mul(out, a)
    return out


def outer(a):
    return mul(a, transpose(a))


def form(a, m, b):
    return mul(transpose(a), mul(m, b))[0][0]


def cut(m):
    return [row[1:] for row in m[1:]]


# p=8/5, r=4. G=[[2,-1],[-1,2]], lambda=1/2, S=(lambda G^-1)^5.
lam, r = F(1,2), 4
G = [[F(2),F(-1)], [F(-1),F(2)]]
S = scale([[122,121],[121,122]], F(1,6**5))
assert mul(S,power(G,5)) == scale(eye(2),lam**5)
# Each pair consists of b_j^2, a_j/b_j, including a pure lower axis.
cols = [(F(121**2,122*6**5),F(122,121)), (F(243,122*6**5),F(0))]
for k in range(3):
    assert sum(b2*(2-ratio)**k for b2,ratio in cols) == mul(S,power(G,k))[1][1]
for b2,ratio in cols:
    t = 2-ratio
    assert 0 < t <= 2
    assert t**5-(1+5*(t-1)+58*(t-1)**2) == (t-1)**2*(t-3)*(t*t+5*t+18)
w = sum(b2*(2-ratio)**5 for b2,ratio in cols)
assert 0 < w < lam**5 < 1
print("Hermite scalar weight:",w,"<",lam**5)

# Independent Schur/completion example; not a supporting optimum.
B, W0 = diag(1,2,3), diag(1,F(1,2),F(1,3))
e = [[F(1)],[F(1)],[F(1)]]
k = mul(W0,e)
kap = form(e,W0,e)
z, u, v, h = kap+2, F(1), F(1,4), F(1,8)
d, b0, c0 = z-u, 1/v, h/v
a0 = d-kap+h*h/v
vcol = [[F(1)],[-1],[-1],[-1]]
W = add(diag(0,1,2,3),scale(outer(vcol),1/(z-kap)))
Z = [[z]+[a[0] for a in k]]+[[k[i][0]]+row for i,row in enumerate(W0)]
assert mul(Z,W) == eye(4)
for t in [F(3,4),F(1),F(3)]:
    beta, x = v-h/t, 1/(d+h*t-kap)
    assert beta > 0 and 0 < a0*x < 1
    R = add(B,scale(outer(e),x))
    D = add(W0,scale(outer(k),-1/(d+h*t)))
    assert mul(R,D) == eye(3)
    assert 1/beta == b0+c0*c0*x/(1-a0*x)
    # Gram identities for an individual graph, with unit illustrative weight.
    J = [scale(transpose(k),-1/(d+h*t))[0]]+eye(3)
    Qj = mul(mul(J,power(R,5)),transpose(J))
    assert cut(Qj) == power(R,5)
    assert cut(mul(Z,Qj)) == power(R,4)
    assert cut(mul(mul(Z,Qj),Z)) == power(R,3)
for t in [F(1,8),F(1,4)]:
    y = -1/(v-h/t)
    assert y > 0 and h*t == h*h/v-c0*c0/(y+b0)
    assert sum(k[i][0]**2/(W0[i][i]+1/y) for i in range(3)) == (
        kap-sum(1/(B[i][i]+y) for i in range(3)))
    assert (y+b0)*(a0+sum(1/(B[i][i]+y) for i in range(3))) > 3
print("Schur branches and three adjacent powers: OK")

# Common chain: f perpendicular to e and Be in dimension 3.
f = [[F(1)],[-2],[1]]
fhat = [[F(0)]]+f
for x in [F(0),F(2,3),F(2)]:
    R = add(B,scale(outer(e),x))
    span = set()
    for i in range(3):
        left = mul(power(B,i),f)
        assert mul(power(W,i),fhat) == [[F(0)]]+left
        assert mul(power(R,i),f) == left
        for j in range(3):
            right = mul(power(B,j),f)
            for l in [3,4,5]:
                span.add(l+i+j)
                assert form(left,cut(power(W,l)),right) == form(fhat,power(W,l+i+j),fhat)
                assert form(left,power(R,l),right) == form(f,power(R,l+i+j),f)
    assert span == set(range(3,10))
print("common-chain moment indices:",sorted(span))

# An independent signed measure matching the whole required moment window.
# Positive atoms at 1,3,5,7; negative atoms at 2,4,6,8.  The atom 1 drops out.
def moment(k):
    return sum(F((-1)**i*comb(7,i),(i+1)**3)*(i+1)**k for i in range(8))


assert all(moment(k) == 0 for k in range(3,10))
assert moment(0) > 0 and moment(1)-moment(0) < 0
print("quadrature sign after removing tau=1:",moment(1)-moment(0),"< 0")
