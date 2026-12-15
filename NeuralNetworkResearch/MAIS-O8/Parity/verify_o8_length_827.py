"""Exact finite hypotheses for LENGTH-827. Python 3.10+ standard library."""
from fractions import Fraction as F
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

L, n, b, a, mu = 827, 227, 12, 5, 5
H = L-n-F(mu+a*L, b)
g = F(a, b)
P = (n-1)*b//2+mu
D = n*P
tau = F(1691,5000)
q = 1-F(tau,b*L)
r = L-(n+1)//2
scale = 1_000_000
# Convex polygons in units of 1/scale, in counterclockwise order.
POLYGONS = (
    (
        (10608, -152333),
        (14501, -157019),
        (46561, -154712),
        (53604, -152024),
        (58551, -147958),
        (62441, -144380),
        (65018, -139338),
        (56276, -126406),
        (49030, -125243),
        (42955, -126414),
        (37517, -129058),
        (31996, -132901),
        (25850, -137737),
        (20794, -142190),
        (15707, -147037),
    ),
    (
        (77633, -109610),
        (79394, -119444),
        (82790, -126872),
        (85733, -128633),
        (89247, -130505),
        (90020, -130733),
        (91829, -130333),
        (95189, -129027),
        (95203, -128978),
        (88695, -104800),
        (87761, -103233),
        (86658, -102760),
        (82997, -103668),
        (80124, -105113),
        (78724, -106555),
    ),
)


def dot(x, y):
    return x[0]*y[0]+x[1]*y[1]


def diff(x, y):
    return (x[0]-y[0], x[1]-y[1])


def cross(x, y):
    return x[0]*y[1]-x[1]*y[0]


def check_data():
    assert (H, P, D) == (255, 1361, 308947)
    assert 1 < H < (L+1)//2 and 0 < mu < b and gcd(a,b) == 1
    assert all(P % j for j in range(2, isqrt(P)+1)) and L < P
    M = [0]*5
    ties = []
    for c in range(1, L+1):
        for p in range(L+1):
            h = b*(p-255)-a*c
            if p == c or h < 0:
                continue
            s = 1 if c > p else -1
            if h == 0:
                ties.append((s,p,c))
            M[0] += s
            M[1] += s*p
            M[2] += s*c
            M[3] += s*h
            M[4] += h*h
    assert M == [-241914, -148241532, -55317283, -762055129, 3010908870805]
    N, U, V, A, S = M
    assert gcd(A, D) == 1
    w = F(-A, D)
    eps = F(L, L+w)
    assert eps == F(255499169, 1017554298) and 1+w > 2*L
    assert len(ties) == 68 and sum(y<0 for y, p, c in ties) == 36
    assert all((p-255)*b == a*c and c < L for y,p,c in ties)
    top = [(p, b*(p-255)-a*L) for p in range(L) if b*(p-255)>a*L]
    assert len(top) == n and sum(h for p,h in top) == D
    assert sum(p for p,h in top) == n*r
    K = eps*(S+w*sum(h*h for p,h in top))/(4*b*b*L**4)
    V2 = (H*H+1+g*g)/(L*L)
    assert 0 < 2*V2/K < 47 < 12/eps
    GF0 = N+w*n
    GFp, GFc = U+w*n*r, V+w*n*L
    assert -H*GF0+GFp-g*GFc == 0
    Fw = (b*GFp/L**2, b*GFc/L**2)
    print("L", L, "eps", eps, "W", 1+w, "K", K, "q0", q)
    return ties, A, Fw


def contact(ties):
    # T0=n(1,r,L). A difference parallel to T0 would have zero c-L component.
    assert (255**2*b*b + b*b + a*a) % P and (1+r*r+L*L) % P
    assert (-255*b+b*r-a*L)*n == D
    parts = [0]
    for y,p,c in ties:
        assert (1+r*p+L*c)%P and (L-c)%P
        parts.append((parts[-1]+y*(c-L))%P)
    words = parts + [(parts[-1]-v)%P for v in parts[1:-1]]
    assert len(set(words)) == 2*len(ties)
    print("distinct sector residues", len(words))


def pos(t, bb, length):
    j = min(length, max(0, t//bb+1))
    return t*j-bb*j*(j-1)//2


def charge(side, h, aa, bb):
    total = 0
    for k in range(L):
        t = h+aa*k
        z = pos(t, bb, L+1)
        if side == "C":
            total += z-pos(t,bb,k)-pos(t,bb,k+1)
        else:
            total += pos(t,bb,L-k)+pos(t,bb,L-k+1)-z
    return total


def persistent():
    # A probe-tied persistent direction with >= 2 training ties
    # would have h-p-t*c/j, gcd(j,t)=1, t>j, c a multiple of j.
    h = (L+1)//2
    count, closest = 0,None
    for t in range(2, h//2+1):
        for j in range(1,t):
            if gcd(t,j)>1:
                continue
            A = 0
            for c in range(1, h*j//t+1):
                w = h*j-t*c
                A += pos(w,j,c)+pos(w,j,c+1)-pos(w,j,L+1)
            assert A != 0
            closest = abs(A) if closest is None else min(closest, abs(A))
            count += 1
    print("persistent probe candidates", count, "min absolute imbalance", closest)


def isolate(A):
    assert (-A)*sum(max(0,p-(L+1)//2) for p in range(L))*6 > D*(L**3-L)
    assert sum(k*(k-L if 2*k < L else 3*k-2*L) for k in range(L)) > 0
    assert charge("C", n*b+mu, a, b) == A
    count = calls = 0
    winners = set()
    for nn in range(1, L+1):
        stride = nn//gcd(2*D,nn)
        for m in range(stride, L*nn*(nn+1)//(2*D)+1, stride):
            target = 2*m*D//nn
            blo = (target+nn)//(nn+1)
            bhi = min(L,target//(nn-1)) if nn>1 else L
            for bb in range(blo, bhi+1):
                gap = target-(nn-1)*bb
                if gap % 2 or not 2 <= gap <= 2*bb:
                    continue
                count += 1
                for side in ("C", "B"):
                    h = (nn-(side=="B"))*bb+gap//2
                    lo, hi = (1,L) if side=="C" else (bb+1,L)
                    while lo <= hi:
                        aa = (lo+hi)//2
                        S = charge(side, h, aa, bb)
                        calls += 1
                        if S == m*A:
                            if gcd(aa,bb) == 1:
                                winners.add((side, nn, aa, bb, gap//2))
                            break
                        if S < m*A:
                            hi = aa-1
                        else:
                            lo = aa+1
    print("top tuples", count, "charges", calls, "primitive winners", winners)
    assert winners == {("C", n, a, b, mu)}


def guard(ties, Fw):
    # Force full negative steps on the lower terminal interval.
    price = lambda sign,j: F(b*sum(t[j] for t in ties if t[0]==sign), L*L)
    Gn = [price(-1,j) for j in (1,2)]
    Gp = [price(1,j) for j in (1,2)]
    low = [(Fw[j]-Gp[j])/(b*L) for j in range(2)]
    high = [(Fw[j]+Gn[j])/(b*L) for j in range(2)]
    cutoff = F(3,10)
    assert min(low)>0 and Gp[0]>Gn[0] and Gp[1]>Gn[1]
    assert cutoff < tau and cutoff*low[1] > Gn[1]
    cap = max((high[1]+Gp[1]/t)/(2-F(t,b*L))-low[1]
              for t in (cutoff,b*L))
    for z in (F(1,L),F(1)):
        assert (H/L+g*z+1/(H*L))*low[0] > (z-g/(H*L))*cap
    print("lower G", *low, "second coordinate cap", cap)
    candidates = []
    for y,p,c in ties:
        M = [Gp[j]-F(b*sum(t[j+1] for t in ties if t[0]<0 and t[2]>c), L*L)
             for j in range(2)]
        Z = (p+1/H,c-g/H)
        candidates.append((dot(Z,M)/dot(Z,low),c))
    rho, coin = max(candidates)
    assert (rho,coin) == (F(35821100550688,64716794187453),432)
    assert F(1,15000)<1-q*q<1-(1-rho/(b*L))**2<F(1,8900)
    print("projected upper bound", rho, "coin", coin)


def inequalities(poly):
    for i,v in enumerate(poly):
        w = poly[(i+1)%len(poly)]
        d = diff(w,v)
        normal = (-d[1],d[0])
        rhs = dot(normal,v)
        assert all(dot(normal,p)>rhs for p in poly if p!=v and p!=w)
        yield normal,rhs


def clip(poly, axis, positive):
    # Sutherland-Hodgman, retaining equality on both sides.
    out = []
    for i,X in enumerate(poly):
        Y = poly[i-1]
        cx,cy = dot(X,axis),dot(Y,axis)
        if cx*cy < 0:
            out.append(tuple((cx*Y[j]-cy*X[j])/(cx-cy) for j in range(2)))
        if cx == 0 or (cx>0)==positive:
            out.append(X)
    return out


def trap(ties,Fw):
    polygons = [ [tuple(F(x,scale) for x in v) for v in poly] for poly in POLYGONS ]
    controls = [list(inequalities(poly)) for poly in polygons]
    axes = [(p+1/H, c-g/H) for y,p,c in ties]
    for poly in polygons:
        for x,y in poly:
            assert x>0 and g*x+y<0
    assert set(polygons[0]).isdisjoint(polygons[1])
    assert max(x for x,y in polygons[0]) < min(x for x,y in polygons[1])
    for side,poly in enumerate(polygons):
        seen, hits, slack = [], 0, 1
        for j in range(len(ties)+1):
            cell = poly[:]
            for i,Z in enumerate(axes):
                cell = clip(cell, Z, i<j)
                if not cell:
                    break
            if not cell:
                continue
            seen.append(j)
            Dm = tuple(Fw[l]-F(b*sum(t[0]*t[l+1] for t in ties[j:]),L*L)
                       for l in range(2))
            for p in cell:
                middle = tuple((p[i]+Dm[i])/q for i in range(2))
                assert min(middle)>0 and all(dot(Z,middle)>0 for Z in axes)
                val = tuple((middle[i]-Fw[i])/q for i in range(2))
                for normal,rhs in controls[1-side]:
                    gap = dot(normal,val)-rhs
                    cost = abs(normal[0])+abs(normal[1])
                    slack = min(slack,gap/cost)
                    assert gap>0
                hits += 1
        assert seen
        assert slack > F(1,10**9)
        print("polygon", side, "masks", seen, "vertices", hits,
              "slack >=",(slack*10**10)//1,"* 10^-10")


def main():
    ties, A, Fw = check_data()
    contact(ties)
    guard(ties,Fw)
    trap(ties,Fw)
    persistent()
    isolate(A)


if __name__ == "__main__":
    main()
