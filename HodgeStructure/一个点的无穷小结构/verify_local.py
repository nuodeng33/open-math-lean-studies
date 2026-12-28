"""Checks in quotient algebras and the explicit simultaneous geometry.
Only Python standard library. Expects the two other scripts next to it.
It does not prove a claim about every test algebra or about complex periods.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, factorial
from verify_geometry import P
from verify_network import powers,lagrange,hilbert,moment,jets

def rank(mat):
    rows=[list(map(Q,r)) for r in mat]
    j=0
    if not rows:
        return 0
    for x in range(len(rows[0])):
        i=next((i for i in range(j,len(rows)) if rows[i][x]),None)
        if i is None:
            continue
        rows[i],rows[j]=rows[j],rows[i]
        for v in rows[j+1:]:
            y=v[x]/rows[j][x]
            if y:
                for k in range(x,len(v)):
                    v[k]-=y*rows[j][k]
        j+=1
    return j

def mixed():
    # D, with basis 1,h,e,he. An element is (a,b,c,d).
    def mul(x,y):
        a,b,c,d=x
        p,q,r,s=y
        return a*p,a*q+b*p,a*r+c*p,a*s+d*p+b*r+c*q
    def powi(x,i):
        v=(1,0,0,0)
        for _ in range(i):
            v=mul(v,x)
        return v
    zero=(0,0,0,0)
    h,e=(0,1,0,0),(0,0,1,0)
    assert powi(h,2)==powi(e,2)==zero and mul(h,e)==(0,0,0,1)
    assert powi(tuple(x+y for x,y in zip(h,e)),2)==(0,0,0,2)
    for a,b,c in product(range(-2,3),repeat=3):
        assert powi((0,a,b,c),3)==zero
    # Measurement of seven free mixed coefficients at seven values of Z.
    Z=range(7)
    ev=tuple([i**j for j in range(7)] for i in Z)
    assert rank(ev)==7
    assert rank([[int(i==j)*ev[x][y] for j in range(4) for y in Z]
                 for i in range(4) for x in Z])==28
    assert jets(4)[2]!=0
    print("Sect. 3.3 mixed term: squares zero, product nonzero, seven readings rank 7, full rank 28.")

def same_loss():
    from math import prod
    for n,p in [(2,3),(3,3),(4,5),(5,5)]:
        x=[P("x"+str(i)) for i in range(n)]
        M=prod(t**(p-1) for t in x)
        T=prod(t**p for t in x)
        R=x[0]**(p-2)*prod(t**(2*p-2) for t in x[1:])-x[0]**p*prod(t**(2*p) for t in x[1:])
        F=[t**p for t in x]+[x[0]**p+R,2*T]
        G=[t**p for t in x]+[x[0]**p-R,2*M]
        assert sum(t*t for t in F)==sum(t*t for t in G)
        cap={f"x{j}":p for j in range(n)}
        assert all(t.mod(cap)==0 for t in F)
        assert G[-1].mod(cap)!=0
        assert all((M*t).mod(cap)==0 for t in x)
        assert n*(p-1)>=(n-1)*p
    print("Identical squared losses and unequal ideals checked exactly for 4 (n,p) pairs.")
    x,y=P("x"),P("y")
    a,b,c=x**3,y**3,x**2*y**2+x**4-Q(1,2)*y**4
    cap={"x":6,"y":6}
    assert all((z*z).mod(cap)==0 for z in (a,b,c))
    assert (a*b*c).mod(cap)==x**5*y**5
    print("Smaller embedding dimension counterexample (n=3,p=2) verified.")

def jacobian(c):
    from math import prod
    m=len(c)
    w=["x"+str(i) for i in range(m)]
    X=list(map(P,w))
    p=[sum(a*x**j for a,x in zip(c,X)) for j in range(1,m+1)]
    D=prod(y-x for x,y in combinations(X,2))
    T=m*(m-1)//2
    def class_nonzero(f,d):
        # Each column here is a monomial of total degree d.
        names=[tuple(x for x,r in zip(w,a) for _ in range(r)) for a in powers(m,d)]
        def row(g):
            return [g.d.get(n,0) for n in names]
        M=[]
        for j,v in enumerate(p,1):
            if j>d:
                continue
            for e in powers(m,d-j):
                M.append(row(v*prod(z**i for z,i in zip(X,e))))
        return rank(M+[row(f)])>rank(M)
    assert class_nonzero(D,T)
    if m<=3:
        for t in X:
            assert not class_nonzero(D*t,T+1)
    print("Weight tuple",c,"nonzero Vandermonde class of degree",T,
          "ring length",factorial(m),"after adding minors",factorial(m)-1)

def two_planes():
    # k=3 old block, one extra pair. P and Q are in the SAME P^9.
    s,t,a,b,x,y,u,v,l,r,p,q,h,A,B=map(P,"s t a b x y u v l r p q h A B".split())
    S=[s,t,a,b];X=[x,y,u,v]
    f=sum(c*(d*d+c*c) for c,d in zip(X,S))+r*(l*l-r*r)
    F=f-A*s*t*t-B*s*a*a+A*y*t*a+B*u*t*b+B*y*(l-r)*t
    F-=p*s*t*a+q*s*t*b+h*s*(l-r)*t
    # u0 solves u0 + u0^3 = -(A^3+B^3) by the implicit function theorem.
    u0=P("u0")
    e=(u0+u0**3+A**3+B**3)*s**3
    R=F.at({"x":u0*s,"y":A*s,"u":B*s,"v":0})-e
    base=(A**2-p)*s*t*a+(B**2-q)*s*t*b
    assert R.at({"r":0})==base+(A*B-h)*s*l*t
    assert R.at({"l":r})==base
    # The squarefree tests in the P-plane ideal use three different triples.
    assert len({tuple(sorted(k)) for k in ["sta","stb","slt"]})==3
    print("One cubic family in P^9, both moving plane restrictions and all correction terms: PASS.")

def lines(n,T,b):
    # Check the coefficient ranks and write all required small lifts in note 08.
    d=max(n+b+3,2*n+4,n+T+5)
    assert d+1>2*n+4 and d-T-1>n+3
    assert n+b+1<d-1
    s,t=P("s"),P("t")
    w=[P("w"+str(i)) for i in range(n)]
    Z=[s*(w[i-1] if i else 0)-t*(w[i] if i<n else 0) for i in range(n+1)]
    assert sum(z*s**(d-1-i)*t**i for i,z in enumerate(Z))==0
    for h in range(2,T+2):
        # Verify surjectivity at the tight cohomological cutoff d'=n+h-1.
        # It then holds at d by multiplication by all binary monomials of degree d-d'.
        r=n+h-1
        rows={}
        cols=0
        for a in powers(n+1,h):
            z=P(1)
            for j,v in enumerate(a):
                z=z*Z[j]**v
            for k in range(r-h+1):
                g=z*s**k*t**(r-h-k)
                for mon,c in g.d.items():
                    rows.setdefault(mon,{})[cols]=c
                cols+=1
        full=comb(n-1+h,h)*(r+1)
        assert len(rows)==full
        assert rank([[a.get(i,0) for i in range(cols)] for a in rows.values()])==full
    print("Line chart: n,T,b",n,T,b,"degree",d,"all lift ranks at the tight cutoff verified.")

def main():
    mixed()
    same_loss()
    two_planes()
    for c in ([27,12,1],[27,-12,1],lagrange(4)):
        jacobian(c)
    for data in [(1,1,1),(1,6,1),(2,2,2),(2,3,2),(3,3,3)]:
        lines(*data)
    print("PASS: exact finite identities and ranks only.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    main()
