"""The exchange pencil at zero: normalized bounded six-slot face.

All counts are exact. Requires Python 3.10+ and python-flint 0.9.
No precomputed elimination or Groebner data are read.
"""
from functools import lru_cache
from itertools import zip_longest
from flint import fmpq_mpoly_ctx, nmod_mat


def series(D, n):
    # D = X^d + ... with coefficients in increasing X degree.
    # Dbar(u) = u^d D(1/u); f = Dbar^(-1/2), g=Dbar*f.
    d = len(D)-1
    f = [D[-1]]
    for i in range(1, n+1):
        f.append(-sum((2*i-j)*D[d-j]*f[i-j] for j in range(1,min(i,d)+1))/(2*i))
    g = [sum(D[d-j]*f[i-j] for j in range(min(i,d)+1)) for i in range(n+1)]
    for i in range(n+1):
        assert sum(f[k]*g[i-k] for k in range(i+1)) == int(i == 0)
    return f,g


def odd_slots_vanish():
    """Macaulay fullness proves B^15 and S^7 vanish over characteristic zero."""
    ctx = fmpq_mpoly_ctx.get(['A','B','d','R','S','c'])
    A,B,d,R,S,c = ctx.gens()
    w = (2,3,4,6,7,8)
    one = ctx.constant(1)
    D = [c,S,R,5*A*B/2,d,B,A,0,one]
    f,g = series(D,29)
    RY = {j:2*sum(f[k]*g[32-j-k] for k in range(12-j)) for j in (11,10,9,8,7,6,5,3)}
    equations = [f[j] for j in (13,14,15,17)]
    equations += [RY[j] if j > 6 else RY[j]-D[j]*RY[8] for j in (11,10,9,7,6,5,3)]
    p = 65521
    assert all(p%i for i in range(2,257))

    @lru_cache(None)
    def monomials(n,i=0):
        if n < 0:
            return []
        if i == len(w):
            return [()] if n == 0 else []
        return [(j,)+v for j in range(n//w[i]+1) for v in monomials(n-j*w[i],i+1)]

    def wt(exp):
        return sum(a*b for a,b in zip(w,exp,strict=True))

    polys = []
    for q in equations:
        terms = [(t,int(v.numerator)*pow(int(v.denominator),-1,p)%p) for t,v in q.terms()]
        degree = wt(terms[0][0])
        assert all(wt(t) == degree for t,x in terms)
        polys.append((degree,terms))
    for n,nr,nc in ((45,1139,748),(49,1821,1041)):
        columns = {m:i for i,m in enumerate(monomials(n))}
        assert len(columns) == nc
        matrix = nmod_mat(nr,nc,p)
        row = 0
        for deg,terms in polys:
            for u in monomials(n-deg):
                for t,x in terms:
                    col = columns[tuple(a+b for a,b in zip(t,u,strict=True))]
                    matrix[row,col] = x
                row += 1
        assert row == nr and matrix.rank() == nc
        print('Macaulay',n,nr,nc,'full column rank modulo',p,flush=True)


def odd_matrix():
    ctx = fmpq_mpoly_ctx.get(['A','d','b','c'])
    A,d,b,c = ctx.gens()
    one,zero = ctx.constant(1),ctx.constant(0)

    def mul(P,Q):
        z = [zero]*(len(P)+len(Q)-1)
        for i,x in enumerate(P):
            for j,y in enumerate(Q):
                z[i+j] += x*y
        return z

    def add(*args):
        return [sum(row,zero) for row in zip_longest(*args,fillvalue=zero)]

    def scale(P,r):
        return [x*r for x in P]

    def shift(P,n):
        return [zero]*n+P

    D = [c,b,d,A,one]
    f,g = series(D,13)
    M = list(reversed(f[:7]))
    V = [2*sum(D[4-k]*f[i-k] for k in range(1+i-8)) for i in (10,9,8)]
    N2 = -2*g[11]
    rho = 2*g[12]-A*g[11]+A*N2
    F = -2*g[13]+3*A*g[12]+(3*d-15*A*A/4)*g[11]
    E = add(mul(M,M),[rho,-N2])
    H = add(scale(mul(D,M),2),V)
    columns = [E,add(shift(E,1),shift(H,3)),add(shift(E,2),scale(shift(H,3),-5*A/2)),
               H,shift(H,1),shift(H,2),add(shift(H,4),scale(shift(H,3),A)),
               M,mul(D,D),shift(D,2),shift(D,1),D,V,shift([one],14)]
    cols = [[q[k] if k < len(q) else zero for k in range(15)] for q in columns]
    keep = list(range(14))
    rows = list(range(1,15))
    for j,i in ((2,14),(1,13),(0,12),(4,11),(3,10),(8,8),(9,6),(10,5),(11,4)):
        coeff = cols[j][i]
        assert coeff.is_constant() and coeff
        rows.remove(i)
        keep.remove(j)
        for h in keep:
            a = cols[h][i]/coeff
            if a:
                for k in rows:
                    cols[h][k] -= a*cols[j][k]
    assert rows == [1,2,3,7,9] and keep == [5,6,7,12,13]

    def det(r,c):
        @lru_cache(None)
        def minor(mask):
            if not mask:
                return one
            row = r[len(c)-len(mask)]
            return sum((-1)**i*cols[j][row]*minor(mask[:i]+mask[i+1:]) for i,j in enumerate(mask))
        return minor(tuple(c))

    J = det(rows,keep)
    rank = det([1,3,7,9],keep[:4])
    tau = det([1,3,7,9],keep[:3]+[13])
    assert all(sum((i+1)*x for i,x in enumerate(m)) == 34 for m,_ in J.terms())
    return ctx,f[7],F,N2,J,rank,tau


def count():
    ctx,f7,F,N2,J,rank,tau = odd_matrix()
    A,d,b,c = ctx.gens()
    o,I = ctx.constant(0),ctx.constant(1)
    r = f7.derivative('c')
    n = -f7.subs({'c':0})
    assert f7 == c*r-n
    assert r == 35*A**3/32-15*A*d/8+3*b/4
    r0 = 5*d/2-35*I/24
    guard = 480*d**3-480*d**2-126*d+157
    assert (n.compose(I,d,r0,c)/guard).is_constant() and n.compose(I,d,r0,c)
    F0,J0 = (p.compose(I,d,r0,c) for p in (F,J))
    assert F0.resultant(J0,'c').gcd(guard).is_one()
    print('A=1, r=0 excluded over characteristic zero')

    def norm(P):
        return P.subs({'A':1})

    def project(P):
        h = norm(P)
        deg = h.degrees()[-1]
        out = o
        for i in range(deg+1):
            coeff = ctx.from_dict({(0,x,y,0):z for (_,x,y,j),z in h.terms() if j==i})
            out += coeff*norm(n)**i*norm(r)**(deg-i)
        while out and not out%norm(r):
            out = out/norm(r)
        return out

    f0,j0 = project(F),project(J)
    assert f0.degrees() == (0,9,6,0) and j0.degrees() == (0,20,16,0)
    # A zero of the discarded cubic could support a second b away from
    # r=0. Translate b by r0, reduce modulo the cubic, and remove that axis.
    cleaned = []
    for poly,k in ((f0,3),(j0,5)):
        a = poly.compose(I,d,b+r0,c)%guard
        assert not a%(b**k)
        cleaned.append(a/(b**k))
    assert cleaned[0].resultant(cleaned[1],'b').gcd(guard).is_one()
    print('No hidden off-axis intersection over a root of the cubic')
    W = j0.resultant(f0,'b')
    assert not W%(guard**15)
    Z = W/(guard**15)
    assert Z.degrees() == (0,112,0,0)
    assert Z.gcd(Z.derivative('d')).is_one() and Z.gcd(guard).is_one()
    assert Z.gcd(f0.compose(I,d,r0,c)).is_one()
    for q in (f0,j0):
        m = q.degrees()[2]
        top = ctx.from_dict({(0,x,0,0):v for (_,x,k,_),v in q.terms() if k == m})
        assert Z.gcd(top).is_one()
    for q in (N2,rank,tau):
        assert Z.gcd(project(q).resultant(f0,'b')).is_one()
    print('A=1: simple resultant degree 112, no leading, square or rank loss')
    assert f7.compose(o,d,b,c) == -3*b*(5*d*d-4*c)/16
    assert F.compose(o,d,b,5*d*d/4) == -b*d**2*(d**3+5*b**2)/8
    expected = -675*b**4*d**2*(2*d**9+16*d**6*b**2-122*d**3*b**4+17*b**6)/2048
    assert J.compose(o,d,b,5*d*d/4) == expected
    assert 2*(-5)**3+16*(-5)**2-122*(-5)+17 != 0
    print('A=0: necessary axes confirmed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required.')
    odd_slots_vanish()
    count()
