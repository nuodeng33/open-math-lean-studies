"""Finite-field checks of GENERAL-BINARY. Uses python-flint, no stored cache."""
from flint import nmod_poly, nmod_mat

if not __debug__:
    raise RuntimeError("enable assertions")

p = 998244353
X = nmod_poly([0, 1], p)
one, zero = X**0, X**0 - 1


def geometric(t, m):
    if m == 0:
        return one, zero
    a, b = geometric(t, m // 2)
    aa, bb = a*a, (one+a)*b
    return (aa*t, bb+aa) if m % 2 else (aa, bb)


def product(A, dA, B, dB):
    return A*B, [v*B for v in dA] + [v*A for v in dB]


def check(r, b, M, delta=13, eps=7):
    G = 2**b
    a = G*M
    h = r + 1
    # Direct evaluation of the gates and their Jacobians, with exactly the columns
    # selected in the proof. The derivative lists in disjoint subtrees use disjoint
    # scalar labels.
    z = X**M
    w = X**a
    V = [X**i for i in range(a)]
    nodes = [(v, []) for v in V]
    # Keep every beta. Omit exactly the higher injection of B_{s,i}
    # into its own chain, for each 1 <= s <= r.
    def inject(i, omit):
        if not omit:
            return V
        return V[:len(V)-a+i] + V[len(V)-a+i+1:]

    D = 1
    E = G
    for s in range(1, r + 1):
        nxt = []
        for i, (t, dt) in enumerate(nodes):
            A = w**s + (delta*pow(2, i, p) % p)*w**(2*s)
            v, dv = product(A + eps*t, [eps*d for d in dt] + inject(i, s > 1),
                            w**(2*s+1)+X**i, V)
            nxt.append((v - A*w**(2*s+1), dv))
        nodes = nxt
        V.extend(y for y, dy in nodes)
        D = 2*D + 4*s + 1
        E += G*(4*s + 1)
    assert D == 10*2**r - 4*r - 9
    assert len(V) == a*h and all(q.degree() <= a*D for q in V)
    L = h*h
    slots = [[j] for j in range(G)]
    off = [0]*G
    for _ in range(b):
        nxt, newslots = [], []
        for j in range(len(slots)//2):
            A = slots[2*j]
            B = slots[2*j+1]
            for u in A:
                off[u] += h + L
            for u in B:
                off[u] += h
            newslots.append(A+B)
            for i in range(M):
                U, dU = nodes[2*j*M+i]
                T, dT = nodes[(2*j+1)*M+i]
                v, dv = product(w**h+eps*U, [eps*d for d in dU]+inject(2*j*M+i, len(A) == 1),
                                w**(h+L)+eps*T, [eps*d for d in dT]+inject((2*j+1)*M+i, len(B) == 1))
                nxt.append((v-w**(2*h+L), dv))
        nodes, slots = nxt, newslots
        D = 2*D + 2*h + L
        E = 2*E + G*(2*h+L)
        L = 2*L + h
    assert len(nodes) == M and L == G*h*(h+1)-h
    assert E >= G*L
    n0 = a*M*L
    n = n0 + a*D
    y = w**L
    # Top tau columns are the final aD coordinate vectors, so it suffices to
    # rank the lower n0 coefficient rows. All base and derivative degrees are
    # checked before truncation.
    P0 = zero
    cols = []
    for i, (q, dq) in enumerate(nodes):
        P0 += q*y**i
        cols += [d*y**i for d in dq+inject(i, b == 0)]
    assert len(cols) == n0-r*a and P0.degree() < n
    assert all(q.degree() < n for q in cols)
    repair = [a*(off[j]+h*h-s*s-1)+j*M+l*(a*L+1)
              for s in range(1, h) for j in range(G) for l in range(M)]
    assert len(set(repair)) == r*a and max(repair) < n0
    repair = set(repair)
    nz = [k for k in range(n0) if k not in repair]
    assert len(nz) == len(cols)
    mat = nmod_mat([[int(q[k]) for k in nz] for q in cols], p)
    rank = mat.rank()+len(repair)
    print("r,b,M =", r, b, M, "degree", n, "rank after top pivots", rank, "/", n0)
    assert rank == n0

    # Recompute P symbolically as Q(z, x^l, 2^l) with a pair (u,v) of
    # exponents indexing each polynomial in z.
    def plus(*xs):
        d = {}
        for c in xs:
            for k, val in c.items():
                d[k] = d.get(k, zero)+val
        return d

    def times(A, B):
        d = {}
        for (j, k), val in A.items():
            for (l, m), w0 in B.items():
                key = (j+l, k+m)
                d[key] = d.get(key, zero)+val*w0
        return d

    def c(q):
        return {(0, 0): one*q}

    # X serves as an indeterminate representing z during this calculation.
    Z = X
    W = Z**G
    qs = []
    for j in range(G):
        t = {(1, 0): Z**j}
        q = t
        for s in range(1, h):
            A = {(0, 0): W**s,
                 (0, 1): (delta*pow(2, j*M, p) % p)*W**(2*s)}
            q = plus(times(A, t), times(times(c(eps), q), plus(c(W**(2*s+1)), t)))
        qs.append(q)
    l0 = h*h
    for _ in range(b):
        qs = [plus(times(plus(c(W**h), times(c(eps), qs[i])),
                         plus(c(W**(h+l0)), times(c(eps), qs[i+1]))),
                   c(-W**(2*h+l0))) for i in range(0, len(qs), 2)]
        l0 = 2*l0+h
    Q, = qs
    P1 = zero
    for (u, v), f in Q.items():
        assert u <= G*h and v <= G and f.degree() <= E
        t = pow(2, v, p)*X**u*y
        fz = sum((int(a0)*z**k for k, a0 in enumerate(f) if a0), zero)
        P1 += fz*geometric(t, M)[1]
    assert P1 == P0
    assert w**D*y**M == X**n


if __name__ == "__main__":
    for case in ((2, 0, 2), (2, 1, 3), (3, 1, 2), (3, 2, 2)):
        check(*case)
