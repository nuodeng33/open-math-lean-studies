"""Exact finite checks for GENERAL-TAPERED.md. Run with Python and python-flint.

The finite examples choose small r,b,k,M directly. The asymptotic simplifications
r >= 2k and 2^r <= mt/2^14 are not needed for the rank calculation. The integer
checks at the end separately exercise those degree bounds at large scales.
"""
from flint import nmod_poly, nmod_mat

if not __debug__:
    raise RuntimeError("enable assertions")

P = 998244353
X = nmod_poly([0, 1], P)
ONE = X**0
ZERO = ONE - ONE


def geometric(t, m):
    """Return t^m and 1+...+t^(m-1)."""
    if m == 0:
        return ONE, ZERO
    a, b = geometric(t, m // 2)
    aa, bb = a*a, (ONE+a)*b
    return (aa*t, bb+aa) if m % 2 else (aa, bb)


def mult(A, da, B, db):
    """At the control origin, da and db use disjoint sets of active columns."""
    return A*B, [q*B for q in da] + [q*A for q in db]


def qp(*terms):
    """Addition in F_P[z,A,B] as a table of polynomials in z."""
    out = {}
    for term in terms:
        for key, f in term.items():
            out[key] = out.get(key, ZERO)+f
    return out


def qt(a, b):
    out = {}
    for (i, j), f in a.items():
        for (u, v), g in b.items():
            key = (i+u, j+v)
            out[key] = out.get(key, ZERO)+f*g
    return out


def qc(f):
    return {(0, 0): ONE*f}


def fixed_group(r, h, G, M, mj, c, y, ns, es, moves, eps, delta):
    """Recompute the fixed contribution using the trivariate Q and geometric sums."""
    # X here denotes the formal z until the last loop.
    cols = []
    assert c % M == 0 and mj % M == 0
    for d in range(G):
        start = c + d*mj
        t = {(1, 0): X**(start//M)}
        f = t
        for s in range(1, h+1):
            assert ns[s] % M == es[s] % M == 0
            A = {(0, 0): X**(ns[s]//M),
                 (0, 1): (delta*pow(2, start, P) % P)*X**(2*ns[s]//M)}
            f = qp(qt(A, t), qt(qt(qc(eps), f), qp(qc(X**(es[s]//M)), t)))
        cols.append(f)
    for q1, q2 in moves:
        assert q1 % M == q2 % M == 0
        cols = [qp(qt(qc(eps*X**(q1//M)), cols[i]),
                   qt(qc(eps*X**(q2//M)), cols[i+1]))
                for i in range(0, len(cols), 2)]
    Q, = cols
    out = ZERO
    for (u, v), f in Q.items():
        assert u <= r+1 and v <= 1
        fz = sum((int(a0)*X**(M*i) for i, a0 in enumerate(f) if a0), ZERO)
        out += fz*geometric(pow(2, v, P)*X**u*y, mj)[1]
    return out


def structure(r, b, k, M):
    assert r-k >= b and M > 0
    G, S = 2**b, 2**k
    ms = [M*(S//(2**(j+1))) for j in range(k)]+[M]
    a = G*S*M
    A = [sum(G*mj for j, mj in enumerate(ms) if s <= r-j)
         for s in range(r+1)]
    ns = [sum(A[:s]) for s in range(r+2)]
    es = [2*ns[s]+A[s] for s in range(r+1)]
    lam = [sum(es[:s+1]) for s in range(r+1)]
    assert sum(G*mj*lam[r-j] for j, mj in enumerate(ms)) == ns[-1]**2
    groups = []
    for j, mj in enumerate(ms):
        h = r-j
        N = ns[h+1]
        L = lam[h]
        levels = []
        for v in range(b):
            N1 = ns[h-v+1]
            q1, p1 = N, N+L
            q2, p2 = p1+N1, p1+N1+L
            levels.append((q1, p1, q2, p2, N1))
            L = p2+N1
        assert L == G*lam[h]+sum((N+2*ns[h-v+1])*(G//2**(v+1))
                                for v in range(b))
        groups.append((h, mj, L, levels))
    W = sum(mj*L for h, mj, L, levels in groups)
    assert W >= ns[-1]**2+3*a*ns[-1]*(G-1)//G-5*a**2
    return G, a, A, ns, es, lam, groups, W


def small(r, b, k, M, eps=7, delta=13):
    G, a, A, ns, es, lam, groups, W = structure(r, b, k, M)
    values = [X**i for i in range(a)]
    nodes = [[(f, []) for f in values]]
    # The lists are ordered by the genuine global chain index at each layer.
    # Omit exactly the own-chain injection of B_{s,i} for s >= 1.
    def inject(s, i):
        dst = values[:ns[s+1]]
        if not s:
            return dst
        key = ns[s]+i
        assert i < A[s] and dst[key] == nodes[s][i][0]
        return dst[:key]+dst[key+1:]

    # Track a degree envelope for completely arbitrary scalar controls.
    env = [a-1]
    for s in range(1, r+1):
        nxt = []
        assert len(values) == ns[s]
        n, e = ns[s], es[s]
        for i in range(A[s]):
            f, df = nodes[s-1][i]
            u = X**n+(delta*pow(2, i, P) % P)*X**(2*n)
            f1, df1 = mult(u+eps*f, [eps*d for d in df]+inject(s-1, i),
                           X**e+X**i, values)
            nxt.append((f1-u*X**e, df1))
        nodes.append(nxt)
        values.extend(f for f, df in nxt)
        env.append(max(2*n, env[-1])+max(e, env[-1]))
        assert env[-1] <= a*(10*2**s-4*s-9)

    base, c = 0, 0
    columns, holes = [], []
    fixed_direct, fixed_geometric = ZERO, ZERO
    bound = 0
    for j, (h, mj, L, levels) in enumerate(groups):
        N = ns[h+1]
        offsets = [0]*G
        starts = [[d] for d in range(G)]
        roots = nodes[h][c:c+G*mj]
        degree = env[h]
        for v, (q1, p1, q2, p2, N1) in enumerate(levels):
            nxt = []
            for d in range(0, len(starts), 2):
                for n0, q in ((d, q1), (d+1, q2)):
                    for leaf in starts[n0]:
                        offsets[leaf] += q
                for l in range(mj):
                    out, dout = ZERO, []
                    for n0, p, q in ((d, p1, q1), (d+1, p2, q2)):
                        i = n0*mj+l
                        f, df = roots[i]
                        inj = inject(h, c+i) if v == 0 else values[:N]
                        x1, dx1 = mult(X**p+eps*f, [eps*d0 for d0 in df]+inj,
                                       X**q, values[:N1])
                        out += x1-X**(p+q)
                        dout.extend(dx1)
                    nxt.append((out, dout))
            degree = max(p2, degree, env[h])+max(q2, env[h-v])
            roots = nxt
            starts = [starts[d]+starts[d+1] for d in range(0, len(starts), 2)]
        assert len(roots) == mj
        for d in range(G):
            for s in range(1, h+1):
                pos = base+offsets[d]+lam[h]-lam[s]+2*ns[s]+c+d*mj
                holes.extend(pos+l*(1+L) for l in range(mj))
        for l, (f, df) in enumerate(roots):
            shift = X**(base+l*L)
            fixed_direct += shift*f
            columns.extend(shift*q for q in df+(values[:N] if b else inject(h, c+l)))
        fixed_geometric += X**base*fixed_group(
            r, h, G, M, mj, c, X**L, ns, es, [(p[0], p[2]) for p in levels], eps, delta)
        assert degree <= 30*a*2**h+4*L
        bound = max(bound, base+(mj-1)*L+degree)
        c += G*mj
        base += mj*L

    D = (30*a*2**(r-k)+4*groups[-1][2]+a-1)//a
    n = W+a*D
    assert bound < n and fixed_direct == fixed_geometric
    assert c == a and base == W
    assert len(holes) == len(set(holes)) == ns[-1]-a and max(holes) < W
    assert all(f.degree() < n for f in columns)
    holes = set(holes)
    keep = [u for u in range(W) if u not in holes]
    assert len(keep) == len(columns)
    # Top tau and the correction rho columns are coordinate vectors.
    mat = nmod_mat([[int(f[u]) for u in keep] for f in columns], P)
    rank = mat.rank()+len(holes)
    print("r,b,k,M =", r, b, k, M, "degree", n, "lower rank", rank, "/", W)
    assert rank == W


def large(t):
    # t in this check is a power of two. This makes floors exact with integers.
    assert t > 0 and not t & (t-1)
    m = 2**t
    r = t+t.bit_length()-1-14
    b = r.bit_length()-1
    k = (r**4-1).bit_length()
    assert 2*k <= r and r-k > b
    G, S = 2**b, 2**k
    avg_numer = sum(j*(S//2**(j+1)) for j in range(k))+k
    assert avg_numer == S-1
    M = ((t*t-1)*m)//(t*t*G*((r+3)*S-avg_numer))
    G, a, A, ns, es, lam, groups, W = structure(r, b, k, M)
    assert ns[-1]+2*a <= m-m//(t*t)
    for (h, mj, L, levels), (_, mj1, L1, _) in zip(groups, groups[1:]):
        assert mj1*L1 > 30*a*2**h+4*L
    D = (30*a*2**(r-k)+4*groups[-1][2]+a-1)//a
    assert t*t*D < m
    print("integer schedule and overflow inequalities, log2 m =", t)


if __name__ == "__main__":
    for args in ((3, 1, 1, 1), (4, 1, 2, 1), (4, 2, 1, 1), (3, 1, 1, 2)):
        small(*args)
    for t in (128, 256, 512, 1024):
        large(t)
