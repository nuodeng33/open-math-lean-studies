"""Seven marks, signed chambers and forced encounters, with exact arithmetic.

Run  python -B marks.py  (Python 3.10+, standard library only).
Use  python -B marks.py data.json  for the optional combinatorial export.

The central data and coordinates are from Sec. 10.6 of Structural Competition
in Computation, Minrui Xu and Zemao Wang, DOI 10.5281/zenodo.25578336, and
https://github.com/nuodeng33/open-math-lean-studies/blob/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/MultiplicationBudget/general-degree/SEVEN-MARK-MAX.md
This program computes real orientations from scratch by rational derivatives
and enclosing intervals. No modular inference or floating point optimization.
The geometric reduction, scope and labels are explained in note 08.
"""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter, deque
import json
import sys


class Poly:
    """Small polynomials in X. Powers of the pencil parameter use the same class."""
    def __init__(self, a):
        self.a = a[:] if type(a) == list else [a]
        while len(self.a) > 1 and not self.a[-1]:
            self.a.pop()
    def __getitem__(self, i):
        return self.a[i] if i < len(self.a) else 0
    def __call__(self, t):
        v = 0
        for x in reversed(self.a):
            v = t*v + x
        return v
    def __add__(self, b):
        b = poly(b)
        return Poly([self[i]+b[i] for i in range(max(len(self.a),len(b.a)))])
    __radd__ = __add__
    def __neg__(self):
        return Poly([-x for x in self.a])
    def __sub__(self, b):
        return self + (-b)
    def __rsub__(self, b):
        return (-self) + b
    def __mul__(self, b):
        b = poly(b)
        out = [0] * (len(self.a)+len(b.a)-1)
        for i, a in enumerate(self.a):
            if a:
                for j, v in enumerate(b.a):
                    if v:
                        out[i+j] += a*v
        return Poly(out)
    __rmul__ = __mul__
    def __pow__(self, n):
        assert n >= 0
        out = Poly(1)
        for _ in range(n):
            out = out*self
        return out


def poly(a):
    return a if isinstance(a, Poly) else Poly(a)


class Jet:
    """First-order Taylor pair, with scalar, rational or polynomial entries."""
    def __init__(self, v, d=0):
        self.v, self.d = v, d
    def __add__(self, b):
        b = jet(b)
        return Jet(self.v+b.v, self.d+b.d)
    __radd__ = __add__
    def __neg__(self):
        return Jet(-self.v, -self.d)
    def __sub__(self, b):
        return self + (-b)
    def __rsub__(self, b):
        return (-self)+b
    def __mul__(self, b):
        b = jet(b)
        return Jet(self.v*b.v, self.v*b.d+self.d*b.v)
    __rmul__ = __mul__


def jet(a):
    return a if isinstance(a, Jet) else Jet(a)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def cross(a, b):
    return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3)]


def quad(u,v,h,s):
    a,b,c,d = s
    return [a*a,2*a*c,2*a*d,2*b*c-u*b*b,2*b*d-v*b*b,2*c*d-h*b*b]


X = Poly([0,1])
p = X**2 + Q(4,5)*(X+1)
A = X**2 + 2*X
C = -Q(55,36)*p - Q(1,10**14)*(231458+11285*X)
E = -Q(73,36)*p + Q(1,10**14)*(2335+251471*X)
D = Q(4,3)*A*A-p*E
J = p*C+D
R = J*J-A*A*D
P = [3,2,0,3]
W = [1,Q(11,6),1,1]
data = [p,2*A,2*A,2*C,2*C,Q(3,2)*E]
G = quad(2,2,Q(3,2),[a+X*b for a,b in zip(P,W)])
mn = [a-b for a,b in zip(G,data)]
assert all(len(g.a) <= 2 for g in mn)
start = ([2,2,6,6,-4,Q(35,2),0,4]+P+W[1:]
         + [Q(g[k],4) for k in (0,1) for g in mn]
         + [1,-1,4,-2,0,-2,-3,0,4,-2,0,-3,-3,1,3,4,-3,1])
assert len(start) == 45


def column(index):
    z = [Jet(Q(a),int(i==index)) for i,a in enumerate(start)]
    d,e,a,b,l,c,j,k = z[:8]
    u,v,h = a-2*d,b-2*e,c-a*e-b*d+2*d*e
    H = Jet(X**8)+a*X**6+b*X**5+l*X**4+c*X**3+j*X**2+k*X
    L = Jet(X**4)+d*X**2+e*X
    T = H*L
    short = [H,L,Jet(X**2),Jet(X)]
    V = [T,*short,Jet(1)]
    B = [H*H,H*X**2,H*X,L*X**2,L*X,Jet(X**3)]
    P0,W0,M,N = z[8:12],[Jet(1),*z[12:15]],z[15:21],z[21:27]
    F = T*T+T*dot(P0,short)+dot(M,B)+dot(z[27:33],V)
    G = T*dot(W0,short)+dot(N,B)+dot(z[33:39],V)
    Y = F*G+dot(z[39:],V)
    assert Y.v[44] == 1 and Y.v[43] == Y.d[44] == Y.d[43] == 0
    # From this line the dummy indeterminate denotes lambda, not X.
    sq = quad(u,v,h,[w*X+t for t,w in zip(P0,W0)])
    six = [x-4*(m+n*X) for x,m,n in zip(sq,M,N)]
    assert all((g.v-b).a == [0] for g,b in zip(six,data))
    _,a1,b1,c1,d1,_ = six
    num,delta = v*c1-u*d1,v*a1-u*b1
    assert num.v.a == delta.v.a == [0]
    assert poly(num.d)[2] == Q(11,6)*poly(delta.d)[2]
    return ([Q(Y.d[i]) for i in range(43)] + [Q(int(index==i)) for i in (0,1)]
            + [Q(poly(Z.d)[i]) for Z in (num,delta) for i in range(3)])


def normals():
    rows = [list(r) for r in zip(*(column(i) for i in range(45)))]
    piv = [43,44,3,5,6]
    mat = [r+[Q(int(i==j)) for j in piv] for i,r in enumerate(rows[:45])]
    det = Q(1)
    for i in range(45):
        h = next(t for t in range(i,45) if mat[t][i])
        if h != i:
            mat[i],mat[h] = mat[h],mat[i]
            det = -det
        pivot = mat[i][i]
        det *= pivot
        row = [x/pivot for x in mat[i]]
        mat[i] = row
        for t,m in enumerate(mat):
            if t != i and m[i]:
                mat[t] = [x-m[i]*b for x,b in zip(m,row)]
    assert det and det.numerator*pow(det.denominator,-1,1000003)%1000003==977927
    ans = []
    for index,u in enumerate(zip(*(r[45:] for r in mat))):
        assert all(dot(r,u)==int(t==piv[index]) for t,r in enumerate(rows[:45]))
        dn = Poly([dot(r,u) for r in rows[45:48]])
        dd = Poly([dot(r,u) for r in rows[48:51]])
        ans.append(dn*p*A-J*dd)
    return ans


# Closed interval back end in fixed point. Every operation rounds outwards.
U = 2**360


class Box:
    def __init__(self, a, b=None):
        if b is None:
            t = Q(a)*U
            self.lo,self.hi = int(t//1),int(-((-t)//1))
        else:
            self.lo,self.hi = a,b
        assert self.lo <= self.hi
    def __add__(self, b):
        b = box(b)
        return Box(self.lo+b.lo,self.hi+b.hi)
    __radd__ = __add__
    def __neg__(self):
        return Box(-self.hi,-self.lo)
    def __sub__(self, b):
        return self+(-b)
    def __rsub__(self, b):
        return -self+b
    def __mul__(self,b):
        b = box(b)
        a = [self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi]
        return Box(min(a)//U,-((-max(a))//U))
    __rmul__ = __mul__
    def sign(self):
        assert self.hi < 0 or self.lo > 0, "Unresolved sign, increase precision"
        return 1 if self.lo > 0 else -1


def box(a):
    return a if isinstance(a,Box) else Box(a)


def roots():
    assert len(R.a)==8
    # Exact numerator for R(c/b). Avoid repeated reduction of rational numbers.
    from math import lcm
    den = lcm(*(Q(t).denominator for t in R.a))
    coeff = [int(t*den) for t in R.a]
    def signat(c,b):
        tot,fac = coeff[-1],1
        for a in reversed(coeff[:-1]):
            fac *= b
            tot = tot*c+fac*a
        assert tot
        return 1 if tot > 0 else -1
    seeds = [-6,Q(-6,5),-1,Q(-2,5),Q(-2,7),Q(2,5),Q(2,3)]
    ans = []
    for t in seeds:
        l,r = int((t-Q(1,2000))*U//1),int((t+Q(1,2000))*U//1)
        assert not ans or ans[-1].hi < l
        b = signat(l,U)
        assert b == -signat(r,U)
        while r-l>1:
            m = (l+r)//2
            if signat(m,U)==b:
                l = m
            else:
                r = m
        ans.append(Box(l,r))
    return ans


def determinant(a):
    if len(a)==1:
        return a[0][0]
    return sum(((-1)**i)*v*determinant([u[:i]+u[i+1:] for u in a[1:]])
               for i,v in enumerate(a[0]))


def signature_catalogue(w, r):
    from itertools import product
    signs = {(0,)*7}
    for zeros in combinations(range(7),r-1):
        base = [w[i][:r] for i in zeros]
        pattern = [0 if i in zeros else determinant(base+[w[i][:r]]).sign()
                   for i in range(7)]
        for z in product([-1,0,1],repeat=r-1):
            v = pattern[:]
            for i,s in zip(zeros,z):
                v[i] = s
            signs.add(tuple(v))
            signs.add(tuple(-s for s in v))
    print("rank",r,":",len(signs),"signed patterns; histogram by zero entries",
          sorted(Counter(x.count(0) for x in signs).items()))
    return signs


triples = list(combinations(range(7),3))
pairs = list(combinations(range(7),2))
n = len(triples)
allbits = (1<<n)-1


def wall_data():
    polys = normals()
    w = []
    for root in roots():
        assert p(root).sign()==1
        s = A(root).sign()
        # Positive multiples of f_i in coordinates d,e,Y3,Y5,Y6.
        w.append([g(root)*s for g in polys])
    print("Seven simple real roots, exact 45x45 Jacobian, pivot and five solve columns verified.")
    sig = {}
    for r in (2,3,4,5):
        sig[r] = signature_catalogue(w,r)
    assert len(sig[2])==29 and len(sig[5])==1291
    # Orient each wall by the third residual at the zero of the first two.
    # This equals the 3-row determinant divided by the first 2-row minor.
    out = []
    for T in triples:
        c = [w[i] for i in T]
        z = cross([a[0] for a in c],[a[1] for a in c])
        out.append([z[2].sign()*dot(z,[a[i] for a in c]) for i in (2,3,4)])
    return out,sig


def fan(v):
    # Each vertex is the intersection of two independent walls, on one of
    # two rays. At multiplicity 4 nontrivial zeros follow from incidence.
    # Perturb within a wall and finally to either side of that wall.
    vertices = {}
    for i,j in combinations(range(n),2):
        s = set(triples[i]+triples[j])
        eq = tuple(k for k,T in enumerate(triples)
                   if k in (i,j) or (len(s)==4 and set(T)<=s))
        if (i,j) != eq[:2]:
            continue
        vec = cross(v[i],v[j])
        assert any(t.lo>0 or t.hi<0 for t in vec)
        zero = sum(1<<a for a in eq)
        bits = sum(1<<k for k in range(n) if k not in eq and dot(vec,v[k]).sign()>0)
        other = bits^allbits^zero
        assert (bits,zero) not in vertices and (other,zero) not in vertices
        star,edges = set(),set()
        for k in eq:
            direction = cross(vec,v[k])
            t = sum(1<<l for l in eq if l!=k and dot(direction,v[l]).sign()>0)
            for y in (bits|t, (bits|t)^zero^(1<<k)):
                edges.add((y,1<<k))
                star.add(y)
                star.add(y^(1<<k))
        assert len(star)==len(edges)==2*len(eq)
        vertices[bits,zero] = (star,edges)
        vertices[other,zero] = ({b^allbits for b in star},
                                 {(b^allbits^z,z) for b,z in edges})
    E_count = Counter(e for S,F in vertices.values() for e in F)
    C = set().union(*(S for S,F in vertices.values()))
    assert set(E_count.values())=={2}
    assert (len(C),len(E_count),len(vertices))==(982,1820,840)
    result = {u:set() for u in C}
    graph = {u:set() for u in C}
    for b,z in E_count:
        result[b].add(b^z)
        result[b^z].add(b)
    for S,F in vertices.values():
        for b in S:
            graph[b].update(S-{b})
    print("35 oriented walls:",len(C),"regions,",len(E_count),"edges,",len(vertices),"vertices")
    return vertices, E_count, result, graph


def bfs(graph, a):
    prev,dist = {a:a},{a:0}
    q = deque([a])
    while q:
        b = q.popleft()
        for c in sorted(graph[b]):
            if c not in dist:
                prev[c],dist[c] = b,dist[b]+1
                q.append(c)
    assert len(prev)==len(graph)
    b = a^allbits
    path = [b]
    while b!=a:
        b = prev[b]
        path.append(b)
    return dist,path[::-1]



def transition_types(result,vertices,graph):
    # A step records which walls flip and the least number touched.
    # Two adjacent sectors may always use the open edge.
    contact = {a:{b:(a^b) for b in ns} for a,ns in result.items()}
    for (_,z),(star,_) in vertices.items():
        for a in star:
            for b in star-{a}:
                if b in contact[a] and b not in result[a]:
                    assert z==contact[a][b]
                contact[a].setdefault(b,z)
    H = {}
    for a,g in graph.items():
        assert g==set(contact[a])
        H[a] = [(b,(a^b).bit_count(),contact[a][b].bit_count()) for b in sorted(g)]
    return H,contact


def profile(a,H,d):
    goal = a^allbits
    h = {b:(a^b).bit_count() for b in H}
    M,S,F,T = ({b:10**5 for b in H} for _ in range(4))
    N = {b:0 for b in H}
    for x in [M,S,F,T]:
        x[a] = 0
    N[a] = 1
    for b in sorted(H,key=h.get):
        for c,q,z in H[b]:
            if h[b]+q==h[c]:
                M[c] = min(M[c],M[b]+1)
                if q==z:
                    S[c] = min(S[c],S[b]+1)
    for b in sorted(H,key=d.get):
        for c,q,z in H[b]:
            if d[b]+1==d[c]:
                F[c] = min(F[c],F[b]+q)
                T[c] = min(T[c],T[b]+z)
                N[c] += N[b]
    return [d[goal],M[goal],S[goal],F[goal],T[goal],N[goal]]


def constrained_path(start,H,contact,kind):
    # Recover one witness per cost rule. Use Dijkstra with a tie breaker.
    from heapq import heappush,heappop
    Q0 = [(0,0,start)]
    goal = start^allbits
    prev,dist = {},{start:(0,0)}
    while Q0:
        cost,aux,a = heappop(Q0)
        if a==goal:
            break
        if dist[a]!=(cost,aux):
            continue
        for b,q,z in H[a]:
            if kind>=1 and (a^start).bit_count()+q != (b^start).bit_count():
                continue
            if kind>=2 and q!=z:
                continue
            score = (cost+1,aux+q*1000+z)
            if b not in dist or dist[b]>score:
                prev[b],dist[b] = a,score
                heappush(Q0,(*score,b))
    route = [goal]
    while route[-1]!=start:
        route.append(prev[route[-1]])
    route.reverse()
    return [route,[contact[a][b] for a,b in zip(route,route[1:])]]


def forced(a,H,d,graph):
    # For each wall: minimum number of flips among shortest paths.
    goal = a^allbits
    rev,_ = bfs(graph,goal)
    small = {b: [1000]*n for b in H if d[b]+rev[b]==d[goal]}
    small[a]=[0]*n
    for b in sorted(small,key=d.get):
        for c,_,_ in H[b]:
            if c in small and d[b]+1==d[c]:
                for k in range(n):
                    small[c][k]=min(small[c][k],small[b][k]+((b^c)>>k&1))
    return {label(triples[k]):m for k,m in enumerate(small[goal]) if m>1}


def constrained_layers(start,H,contacts):
    # Every edge with a minimal containing face is recorded in H.
    # At most e events. Simultaneous minima need not come from the same path.
    # In this example the lexicographic witness will attain both.
    inf = 10**6
    end = start^allbits
    f = {start:[0,0,0,0]}
    best = {start:(0,0,[start])}
    ans = []
    wall = list(map(label,triples)).index("367")
    for budget in range(1,21):
        nxt = {i:l[:] for i,l in f.items()}
        nd = best.copy()
        for a,vals in f.items():
            for b,q,z in H[a]:
                inc = [z,q,(contacts[a][b]>>wall)&1,((a^b)>>wall)&1]
                cur = nxt.setdefault(b,[inf]*4)
                for k in range(4):
                    cur[k] = min(cur[k],vals[k]+inc[k])
                u,v,seq = best[a]
                if b not in nd or (u+z,v+q)<nd[b][:2]:
                    nd[b] = (u+z,v+q,seq+[b])
        best,f = nd,nxt
        if end in f:
            assert best[end][:2] == tuple(f[end][:2])
            ans.append([budget,*f[end],best[end][2]])
    assert [r[:5] for r in ans]==[[17,46,39,6,5],[18,42,37,1,1],
                                   [19,37,35,1,1],[20,35,35,1,1]]
    # All shortest walks to the chosen opposite region must flip 367 five times.
    d,_ = bfs({b:[x[0] for x in ns] for b,ns in H.items()},start)
    ctr = {b:Counter() for b in H}
    ctr[start][0,0]=1
    for b in sorted(H,key=d.get):
        for c,_,_ in H[b]:
            if d[b]+1==d[c]:
                for (touch,flip),m in ctr[b].items():
                    ctr[c][touch+((contacts[b][c]>>wall)&1),flip+(((b^c)>>wall)&1)] += m
    print("Shortest chamber sequences grouped by 367 (minimum contacts, flips):",ctr[end])
    assert all(k[1]==5 for k in ctr[end]) and sum(ctr[end].values())==2592
    print("Budget, contacts, flips, 367 contacts, 367 flips:",[row[:5] for row in ans])
    return ans

def measure(result,graph,vertices):
    H,contacts = transition_types(result,vertices,graph)
    stats = {}
    maxforced = []
    selected = {}
    num_forced = 0
    hist = Counter()
    paths = {}
    for a in sorted(result):
        if a > a^allbits:
            continue
        dist,_ = bfs(result,a)
        assert all(k==(a^b).bit_count() for b,k in dist.items())
        levels,path = bfs(graph,a)
        r = levels[a^allbits]
        stats[a] = profile(a,H,levels)
        compulsory = forced(a,H,levels,graph)
        num_forced += bool(compulsory)
        if len(compulsory)>len(maxforced):
            maxforced = list(compulsory)
            print('  forced repeats',hex(a),stats[a],compulsory)
        if a in [0x9453bc67,0x1b649b3c6,0x1411fc67]:
            selected[hex(a)] = dict(profile=stats[a],forced=compulsory,
                                    paths=[constrained_path(a,H,contacts,k) for k in range(3)])
            print('  selection',hex(a),stats[a],compulsory)
        hist[r] += 1
        paths.setdefault(r,path)
    assert sum(hist.values())==491
    print("491 opposite pairs, shortest event counts allowing high multiplicity:",sorted(hist.items()))
    for r,path in sorted(paths.items()):
        print("  witness",r,[hex(z)[2:] for z in path])
    print('Among 491 opposite pairs, some specific wall forced to reverse extra times:',num_forced)
    for i,msg in enumerate(('free','no repeated flip','no repeated contact','fewest sign changes at optimum','fewest contacts at optimum')):
        print(msg,sorted(Counter(r[i] for r in stats.values()).items()))
    print('Free optimum strictly below no repeated flip:',sum(u<v for u,v,*_ in stats.values()))
    print('Free optimum strictly below no repeated contact:',sum(u<w for u,_,w,*_ in stats.values()))
    assert hist == {16:88,17:214,18:167,19:22} and num_forced==96
    assert sum(u<v for u,v,*_ in stats.values()) == 115
    assert sum(u<w for u,_,w,*_ in stats.values()) == 436
    return paths,stats,selected,constrained_layers(0x1b649b3c6,H,contacts)


def label(t):
    return ''.join(str(i+1) for i in t)


def main():
    v,sig = wall_data()
    vertices,edges,result,graph = fan(v)
    paths,stats,selected,layers = measure(result,graph,vertices)
    if len(sys.argv)>1:
        out = {"triples":list(map(label,triples)),
               "vertices":[[b,z,sorted(star)] for (b,z),(star,ee) in vertices.items()],
               "edges":sorted(edges),"witness":paths, "stats":stats,"selected":selected,"layers":layers}
        with open(sys.argv[1],"w",encoding="utf-8") as f:
            json.dump(out,f,separators=(',',':'))
    print("PASS")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O')
    main()
