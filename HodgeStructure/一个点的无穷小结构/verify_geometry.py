"""Exact polynomial checks for notes 04, 05. Python 3.10+, no dependencies.
This does not compute transcendental periods, prove a Hodge theorem, or check
analytic equivalences. The specified algebraic identities are the scope.
"""
from fractions import Fraction as Q
from math import comb
from collections import Counter


class P:
    """Sparse commutative polynomials. A monomial is a sorted tuple of names."""
    def __init__(self, x):
        if isinstance(x, dict):
            self.d = {k:Q(v) for k,v in x.items() if v}
        elif isinstance(x,str):
            self.d = {(x,):Q(1)}
        elif isinstance(x,P):
            self.d = x.d.copy()
        else:
            self.d = {():Q(x)} if x else {}
    def __add__(self, b):
        out = self.d.copy()
        for k,v in P(b).d.items():
            out[k] = out.get(k,0)+v
        return P(out)
    __radd__ = __add__
    def __neg__(self):
        return P({k:-v for k,v in self.d.items()})
    def __sub__(self,b):
        return self+(-b)
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        b=P(b)
        out={}
        for i,x in self.d.items():
            for j,y in b.d.items():
                m=tuple(sorted(i+j))
                out[m]=out.get(m,0)+x*y
        return P(out)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        v=P(1)
        for _ in range(n):
            v=v*self
        return v
    def __eq__(self,b):
        return self.d==P(b).d
    def df(self,s):
        out={}
        for m,c in self.d.items():
            if s in m:
                u=list(m)
                u.remove(s)
                out[tuple(u)]=m.count(s)*c
        return P(out)
    def at(self,repl):
        out=P(0)
        for m,c in self.d.items():
            term=P(c)
            for x in m:
                term=term*repl.get(x,P(x))
            out=out+term
        return out
    def mod(self,cap):
        return P({m:c for m,c in self.d.items()
                  if all(m.count(x)<k for x,k in cap.items())})
    def __repr__(self):
        return repr(self.d)


def fermat():
    x,y,z,w,k,l=map(P,["x","y","z","w","k","l"])
    F=x**6-y**6+z**6-w**6
    A=lambda a:sum(a**j*x**(4-j)*y**j for j in range(5))
    B=sum(z**(4-j)*w**j for j in range(5))
    C=lambda v:(A(1)-v*A(-1))*B
    # Determinants of the two 2x2 blocks of the complete intersection.
    for a in (1,-1):
        J=sum(a**j*x**(5-j)*y**j for j in range(6))
        assert (x-a*y)*J==x**6-y**6
        assert J.df("y")+a*J.df("x")==6*a*A(a)
    J=sum(z**(5-j)*w**j for j in range(6))
    assert J.df("w")+J.df("z")==6*B
    a,b=k-1,k+1
    G=(a*x+b*y)*y**3*z**2
    K=x**2-y**2
    u=-a**2*y**3*B*z**2
    v=(-4*k*x**3-4*k*x*y**2+a*b*y**3)*B*z**2
    cap={s:5 for s in "xyzw"}
    assert (K*C(k)).mod(cap)==0
    assert 6*C(k)*G==u*F.df("x")+v*F.df("y")
    assert (C(l)*G).mod(cap)==(2*(k-l)*x**4*y**4*B*z**2).mod(cap)
    q=(G*(u.df("x")+v.df("y"))-u*G.df("x")-v*G.df("y")).mod(cap)
    assert q==(12*k*a*x**4*y**2+16*k*b*x**3*y**3+4*k*a*x**2*y**4)*z**4*w**4
    top=-8*k*(k-1)*x**4*y**4*z**4*w**4
    assert (K*q).mod(cap)==top
    print("Sextic: complete-intersection factors, first variation and Maclean obstruction verified as identities in k,l.")


def quintic():
    r,s,Z,w,k,j=map(P,["r","s","Z","w","k","theta"])
    F=r*s*(r**3+s**3)+Z**5-w**5
    U0=r**3+k*s**3
    G=U0*w**2
    D=r*s*w**3
    z=Z-w
    A=r**3+s**3+j*w**3
    B=sum(Z**(4-i)*w**i for i in range(5))
    assert F+j*D==r*s*A+z*B
    assert B.at({"Z":w})==5*w**4
    assert (A*w**2-Q(1,5)*j*B*w).at({"Z":w,"r":0})==s**3*w**2
    assert (A*w**2-Q(1,5)*j*B*w).at({"Z":w,"s":0})==r**3*w**2
    assert z*D*G**2==(Z*w**7-w**8)*r*s*U0**2
    h=-Q(1,5)*(Z*w**3-w**4)
    assert h*F.df("w")==Z*w**7-w**8
    assert Q(1,3)*h.df("w")==Q(1,15)*(4*w**3-3*Z*w**2)
    m=2*k-4*(1+k**2)
    u=k**2*r*s**3-Q(1,15)*m*r**4
    v=(1+Q(4,15)*m)*r**3*s
    assert u*F.df("r")+v*F.df("s")==r*s*U0**2
    div=u.df("r")+v.df("s")
    assert div==r**3+k**2*s**3
    # ell is minus the pole-two integral. First strip the common plane factor.
    red=Q(6,3*2)*h.df("w")*div
    red=red.at({"Z":w})
    assert red==Q(1,5)*w**3*div
    # ell1(s^3*w^3)=c, ell2(r^3*w^3)=-c. Other cross terms vanish.
    assert red.at({"w":1,"s":1,"r":0})-k*red.at({"w":1,"s":0,"r":1})==Q(1,5)*k*(k-1)
    print("Quintic: both pole-reduction identities and the mixed cubic coefficient verified symbolically.")


def cubic_graph(c):
    m=len(c)
    k=max(m*(m-1),m)
    while comb(k,2)<m:
        k+=1
    from itertools import combinations
    pairs=list(combinations(range(1,k+1),2))[:m]
    S=[P("S"+str(i)) for i in range(k+1)]
    X=[P("X"+str(i)) for i in range(k+1)]
    a=[P("a"+str(i+1)) for i in range(m)]
    t=[P("t"+str(i+1)) for i in range(m)]
    F=sum(X[i]*(S[i]**2+X[i]**2) for i in range(k+1))
    cut=F
    sub={"X0":P("u")*S[0]}
    corr=P(0)
    for j in range(1,m):
        for i in range(m):
            row=1+(j-1)*m+i
            prev=X[row-m] if j>1 else S[0]
            cut-=a[i]*prev*S[row]**2
            sub["X"+str(row)]=a[i]**j*S[0]
            corr+=a[i]**(3*j)
    for row in range(m*(m-1)+1,k+1):
        sub["X"+str(row)]=0
    expect=P(0)
    for j,(l,h) in enumerate(pairs,1):
        val=sum(c[i]*a[i]*(X[1+(j-2)*m+i] if j>1 else S[0]) for i in range(m))
        cut+=(val-t[j-1]*S[0])*S[l]*S[h]
        p=sum(c[i]*a[i]**j for i in range(m))
        expect+=(p-t[j-1])*S[0]*S[l]*S[h]
        for z,(b,d) in enumerate(pairs,1):
            mon=[i for i in range(k+1) if i not in (0,b,d)]+[0,l,h]
            assert (len(set(mon))==k+1)==(z==j)
    u=P("u")
    actual=cut.at(sub)-(u+u**3+corr)*S[0]**3
    assert actual==expect
    print("Cubic graph: weights",c,"k =",k,"restriction and diagonal period monomials verified.")


def chain(d):
    # Substitute X_i = a^(2^(i-1)) S_(i+1) in the shorter pencil in note 04.
    # Store huge powers of a by a single integer exponent.
    terms=Counter()
    def put(exp,variables,c):
        terms[(exp,tuple(sorted(variables)))]+=c
    for i in range(1,d+1):
        put(1<<(i-1),[i+1,i,i],1)
    for i in range(1,d):
        put(1<<i,[i+1,i+1,i+2],-1)
    D=1<<(d-1)
    put(3*D,[d+1]*3,1)
    put(1,[1,1,2],-1)
    put(D+1,[d+1,1,2],1)
    assert {k:v for k,v in terms.items() if v}=={(D+1,(1,2,d+1)):1,(3*D,(d+1,)*3):1}


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    fermat()
    quintic()
    for w in ([1,2],[27,12,1],[27,-12,1],[1,2,4,8],[1,2,4,8,16]):
        cubic_graph(w)
    for d in range(3,101):
        chain(d)
    print("Chain pencil: d=3 through 100, all restrictions verified.")
    print("PASS: algebraic checks only.")
