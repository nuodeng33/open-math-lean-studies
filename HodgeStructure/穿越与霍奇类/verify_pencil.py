"""Exact arithmetic for notes 44–47. Standard library, no files or network.

Checks exponent relations, scalar singularity data, root lists, all entries
of a cyclic intersection model, an integral change of basis, a unipotent
word and the finite graph used to generate the exterior-square lattice.
It does not prove the geometric or algebraicity inputs.
"""
from fractions import Fraction as F
from collections import Counter, deque
from itertools import combinations
from math import gcd, prod

gamma = (25, -50, 30, -6, 1)
C = F(3**24, 2**26*5**20)


def det(matrix):
    a = [list(row) for row in matrix]
    n = len(a)
    assert all(len(row) == n for row in a)
    d, sign = 1, 1
    for i in range(n-1):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        for j in range(i+1, n):
            for k in range(i+1, n):
                u = a[i][i]*a[j][k] - a[i][k]*a[j][i]
                assert u % d == 0
                a[j][k] = u//d
        d = a[i][i]
    return sign*a[-1][-1]


def pencil():
    # Affine exponents in the order x,y,z after w=1.
    e = ((0, 0, 2), (3, 0, 1), (5, 1, 0), (0, 5, 0), (0, 0, 0))
    assert sum(gamma) == 0 and gcd(*gamma) == 1
    assert all(sum(x*y for x, y in zip(gamma, col)) == 0 for col in zip(*e))
    minors = [det([e[k] for k in ks]) for ks in combinations(range(4), 3)]
    assert gcd(*minors) == 1
    assert prod(F(a)**a for a in gamma) == C
    x = -5*F(3,10)**4
    y = F(3,10)*x
    assert x**5+5*y**4 == 0 and -F(3,2)*x**5 + 5*x**4*y == 0
    assert -x**6/4+x**5*y+y**5 == -C
    hess = (-F(15,2)*x**4 + 20*x**3*y)*20*y**3 - (5*x**4)**2
    assert hess == -5*x**8
    assert gcd(8+10-25, 50) == 1
    print("torus minors", minors, "t=1 critical point", x, y, "scale", C)


def spectra():
    def roots(n):
        return Counter(F(j,n) for j in range(n))
    pos = sum((roots(n) for n in gamma if n>0), Counter())
    neg = sum((roots(-n) for n in gamma if n<0), Counter())
    a, b = pos-neg, neg-pos
    milnor = Counter((F(1,2)+F(i,6)+F(j,5))%1
                     for i in range(1,6) for j in range(1,5))
    assert a == milnor+Counter([F(0)])
    assert b == Counter([F(1,2)]+[F(j,50) for j in range(1,50) if gcd(j,50)==1])
    assert len(a)==len(b)==sum(a.values())==sum(b.values())==21
    assert not set(a)&set(b)
    print("spectra by primitive order", sorted(Counter(x.denominator for x in a).items()),
          sorted(Counter(x.denominator for x in b).items()))


def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def polynomials():
    # det(1-tA) and det(1-tB), as products of reciprocal cyclotomics.
    A, B = [1], [1]
    for g in gamma:
        p = [1]+[0]*(abs(g)-1)+[-1]
        if g>0:
            A = mul(A,p)
        else:
            B = mul(B,p)
    # B/A = 1 - sum_{j>=1} (v,A^j v)t^j, and q_0=-2.
    D = [1]+[0]*29+[-1]
    g = [1]+[-gram(0,i) for i in range(1,30)]+[1]
    assert mul(B,D)==mul(A,g)
    # Locate the exact primitive-polynomial relation on the orbit.
    cy5 = [1]*5
    cy15 = [1,-1,0,1,-1,1,0,-1,1]
    cy30 = [x*(-1)**i for i,x in enumerate(cy15)]
    cy50 = [int(i%5==0)*(-1)**(i//5) for i in range(21)]
    a = mul([1,-1],mul(cy5,mul(cy15,cy30)))
    b = mul([1,1],cy50)
    assert mul(a,B)==mul(b,A)
    assert len(a)==len(b)==22
    assert all(sum(a[i]*gram(i,j) for i in range(22))==0 for j in range(30))
    return a


def gram(i,j):
    d = min((i-j)%30,(j-i)%30)
    return -2 if d==0 else -int(d<=5)


def dot(u,v):
    return sum(x*y*gram(i,j) for i,x in enumerate(u) if x
               for j,y in enumerate(v) if y)


def vec(i):
    return tuple(int(i==j) for j in range(30))


def plus(u,c,v):
    return tuple(x+c*y for x,y in zip(u,v))


def reflect(u,v):
    return plus(v,dot(v,u),u)


def lattice():
    a = polynomials()
    assert det([[gram(i,j) for j in range(21)] for i in range(21)])==-2
    assert a[0]==1 and a[-1]==-1
    def reduce21(u):
        u = list(u)
        for i in range(29,20,-1):
            k = u[i]
            for j in range(22):
                u[i-21+j] += k*a[j]
        assert not any(u[21:])
        return tuple(u)
    assert all(dot(reduce21(vec(i)),vec(j))==gram(i,j) for i in range(30) for j in range(30))
    u = vec(0)
    for i in (1,6,2,25):
        u = reflect(vec(i),u)
    w = vec(27)
    assert dot(u,u)==dot(w,w)==-2 and dot(u,w)==2
    assert (dot(u,vec(8)),dot(w,vec(8)))==(-1,0)
    for x in map(vec,range(30)):
        ux,wx = dot(u,x),dot(w,x)
        a1 = plus(plus((0,)*30,wx,u),-ux,w)
        a2 = plus((0,)*30,ux+wx,plus(u,1,w))
        y = x
        for n in range(1,9):
            y = reflect(u,reflect(w,y))
            assert y==plus(plus(x,n,a1),n*n,a2)
    print("primitive Gram determinant -2, cyclic rank 21, unipotent word OK")

def comparison():
    # Arithmetic subtests for the comparison in note 45.  Passing these
    # finite tests does not check that any cycle class survives transport.
    p = 59
    r = list(range(5))
    def logder(x):
        return sum(g*prod(x-j for j in r if j!=i)
                   for i,g in enumerate(gamma)) % p
    roots = [x for x in range(p) if not logder(x)]
    assert roots==[14,28,35]
    val = [prod(pow(x-i,g,p) for i,g in enumerate(gamma))%p for x in roots]
    assert val==[45,13,10] and prod(val)%p==9
    assert all((a**3-9)%p for a in val)
    assert sum(i*g for i,g in enumerate(gamma))==-4
    assert prod(pow(g*prod(i-j for j in r if j!=i),g,p)
                for i,g in enumerate(gamma))%p==9
    def entries(s):
        return Counter(F(i,abs(g)) for g in gamma if s*g>0 for i in range(abs(g)))
    pos,neg=entries(1),entries(-1)
    left,right=sorted(pos-neg),sorted(neg-pos)
    joint=Counter()
    for d in range(21):
        row=right+[1-r for r in left if r]+[(r-right[j-d])%1 for j,r in enumerate(left)]
        assert len(row)==62 and all(0<x<1 and 150%x.denominator==0 for x in row)
        assert sum(row)%1==0
        joint.update(row)
    assert joint==Counter({1-x:n for x,n in joint.items()})
    assert joint[F(1,2)]%2==0
    print("mod 59: critical points",roots,"values",val,"joint entries",
          sum(joint.values()),"half entries",joint[F(1,2)])


def distances():
    # Starting with v_8 wedge v_27 and shifting the indices, a reflection
    # at one end moves the other end of a nonadjacent pair by one.
    far = {(i,(i+11)%30) for i in range(30)}
    far |= {(j,i) for i,j in far}
    todo = deque(far)
    while todo:
        i,j=todo.popleft()
        assert gram(i,j)==0
        for k in range(30):
            if gram(i,k)==0 and gram(j,k)==-1 and (i,k) not in far:
                far.update(((i,k),(k,i)))
                todo.extend(((i,k),(k,i)))
    assert len(far)==30*19
    # For d,e=1..5, d+e>=6, reflect the nonedge at its middle.
    # E(i,d) + E(i+d,e) = 0 in the quotient by the conjugate wedges.
    edges = [(i,d) for i in range(30) for d in range(1,6)]
    graph = {u:set() for u in edges}
    for i,d in edges:
        for e in range(6-d,6):
            j,k = (i+d)%30, (i+d+e)%30
            assert (i,k) in far and gram(i,j)==gram(j,k)==-1
            graph[i,d].add((j,e))
            graph[j,e].add((i,d))
    signs = {(0,1):1}
    todo = deque(signs)
    odd = False
    while todo:
        a=todo.popleft()
        for b in graph[a]:
            if b not in signs:
                signs[b]=-signs[a]
                todo.append(b)
            elif signs[b]==signs[a]:
                odd=True
    assert len(signs)==150 and odd
    print("nonedges",len(far)//2,"signed quotient edges",len(signs),"odd cycle",odd)


def grid():
    # Integer tests in U direct sum U, q(x,y)=xy on the second plane.
    # Verify the formula for the lattice of a denominator-N shift on
    # both parities, including a composite denominator.
    for n in (2,3,4,5,6,7,8,9,10,12,15,25,34):
        for x in range(n):
            for y in range(n):
                h = x*y
                if gcd(n,h)!=1:
                    continue
                # Conditions on the f-component c and the two M coordinates.
                for c in (0,1,n,n+1,2*n,n*n-1):
                    for r,s in ((2,1),(-1,-3),(0,n),(x,-y)):
                        p = n*(r*y+s*x)+c*h
                        congr = (p%(n*n)==0)
                        integral = (c*x%n==0 and c*y%n==0 and p%(n*n)==0)
                        assert congr==integral
                inv = pow(h,-1,n*n)
                assert (h*inv-1)%(n*n)==0
                assert h*(-n*n)+n*n*x*y==0
    print("rational shifts: sample lattice membership tests passed")


if __name__=="__main__":
    pencil()
    spectra()
    lattice()
    comparison()
    distances()
    grid()
    print("PASS")
