"""Exact rational checks at d = delta + max(a_i) for a quintic.
The period normalization C in the geometric computation is set to 1.
"""
from fractions import Fraction as Q

roots = (0, 1, 4, 5, 7)
R = (223, -111, 0, 5)
B = (285, -145, 5, 5)


def val(p, r):
    return sum(c*r**i for i,c in enumerate(p))


def deriv(p):
    return tuple(i*c for i,c in enumerate(p) if i)


def mul(p, q):
    u = [0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            u[i+j] += a*b
    return tuple(u)


f = (5,)
for r in roots:
    f = mul(f, (-r, 1))
fp, fpp = deriv(f), deriv(deriv(f))
weights = [Q(val(R,r),val(B,r)) for r in roots]


def setup():
    w = tuple(x-y for x,y in zip(mul(B,deriv(R)),mul(R,deriv(B))))
    assert w == fp + (0,)
    d,c,b,a = B
    disc = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    assert a and disc and all(val(B,r) != 0 and val(fp,r) != 0 for r in roots)
    assert len(set(weights)) == 5
    print('f',f,'B',B,'discriminant',disc,'weights',*[str(q) for q in weights])


def local(j):
    return sum(c * Q(r**j,val(fp,r)) for c,r in zip(weights,roots))


def second(j):
    def term(r):
        p, q = val(fp,r), val(fpp,r)
        return Q((j*r**(j-1) if j else 0)*p - r**j*q, p**3)
    return sum(c*term(r) for c,r in zip(weights,roots))


def pair(m, k, i, j):
    w = [0]*(2*m)
    w[2*k], w[2*k+1] = i, j
    return tuple(w)


def norm(A):
    return {k:v for k,v in A.items() if v}


def act(H, L):
    # precompose the functional by multiplication
    out = {}
    for w, a in H.items():
        for e, b in L.items():
            j = tuple(x-y for x,y in zip(e,w))
            if min(j) >= 0:
                out[j] = out.get(j,0) + a*b
    return norm(out)


def diff(H, t):
    out = {}
    for e,c in H.items():
        if e[t]:
            w = list(e)
            w[t] -= 1
            out[tuple(w)] = c*e[t]
    return out


def transpose(L, t):
    out = {}
    for e,c in L.items():
        w = list(e)
        w[t] += 1
        out[tuple(w)] = c*w[t]
    return norm(out)


def verify(m):
    F = {pair(m,m-1,j,5-j):c for j,c in enumerate(f)}
    J = [{pair(m,m-1,j,3-j):c for j,c in enumerate(B)}]
    for i in range(m-1):
        F[pair(m,i,5,0)] = F[pair(m,i,1,4)] = 1
        J.append({pair(m,i,1,0):1})
    prefix = (0,3)*(m-1)
    L = {prefix+(j,3-j):local(j) for j in range(4)}
    M = {prefix+(j,8-j):second(j) for j in range(9)}
    for i in range(m-1):
        u = list(prefix)
        u[2*i],u[2*i+1] = 1,7
        for j in range(4):
            M[tuple(u)+(j,3-j)] = local(j)
    assert norm(L)
    for t in range(2*m):
        G = diff(F,t)
        assert not act(G,L)
        assert act(G,M) == transpose(L,t)
    for h in J:
        assert not act(h,L)
        for g in J:
            assert not act(h,act(g,M))
    print('verified in dimension',2*m-2, 'support sizes',len(norm(L)),len(norm(M)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    setup()
    print('normalized values of L',*[str(local(j)) for j in range(4)])
    for m in range(3,13):
        verify(m)
