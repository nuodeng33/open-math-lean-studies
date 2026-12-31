"""Exact rational checks of discrete products in 72-73. No topology or lattice index inferred."""
from itertools import product
from fractions import Fraction as Q
from review_handle import t, mm, add, scale, kron, col, eye, zero

def mul(*args):
    M=args[0]
    for N in args[1:]:
        M=mm(M,N)
    return M

def block(A,B,C,D):
    return [x+y for x,y in zip(A,B)]+[x+y for x,y in zip(C,D)]
def plus(A,b=1):
    return add(eye(len(A)),scale(b,A))

W=[[0,1],[-1,0]]
def outer(a,b):
    return mul(a,t(b),W)

def cross(x,p,S):
    m,n=len(S),len(S[0])
    return block(zero(2*n,2*n),kron(outer(x,p),t(S)),
                 kron(outer(p,x),S),zero(2*m,2*m))

def central(y,R,m):
    n=len(R)
    return block(kron(outer(y,y),R),zero(2*n,2*m),zero(2*m,2*n),zero(2*m,2*m))

def ops():
    x,p,y,q=col(2,-1),col(-1,1),col(3,2),col(2,1)
    a,c=Q(-3,7),Q(2,5)
    S=[[2,4,3,5],[0,2,4,1]]
    R=[[1,2,3,0],[2,5,0,1],[3,0,1,2],[0,1,2,3]]
    m,n=2,4
    omega=block(kron(W,eye(n)),zero(2*n,2*m),zero(2*m,2*n),kron(W,eye(m)))
    X,Y=cross(x,p,S),cross(x,q,S)
    Z=central(y,R,m)
    G=plus(Z,a)
    for U in X,Y,Z:
        assert mul(t(plus(U)),omega,plus(U))==omega
        assert mm(U,U)==zero(len(U),len(U))
    comm=mul(plus(X,c),plus(Y,c),plus(X,-c),plus(Y,-c))
    assert comm==plus(central(x,mm(t(S),S),m),2*c*c*mul(t(p),W,q)[0][0])
    b=a*mul(t(y),W,x)[0][0]
    triple=mul(plus(X,-c),G,plus(X,2*c),plus(Z,-a),plus(X,-c))
    assert triple==plus(cross(y,p,mm(S,R)),2*c*b)
    # A nonscalar Gram matrix on the three filtered rows, all rows use the same null input.
    A=[[1,3,1],[3,2,2],[1,2,3]]
    U=kron(A,outer(x,x))
    result=eye(6)
    for e,h in product((-1,1),repeat=2):
        signs=(1,e,h)
        J=kron([[int(i==j)*s for i,s in enumerate(signs)] for j in range(3)],eye(2))
        result=mm(result,plus(mul(J,U,J),e*c))
    assert result==plus(kron([[0,3,0],[3,0,0],[0,0,0]],outer(x,x)),4*c)
    print("discrete commutator, palindrome and four signed conjugates: PASS")

def basis():
    # Two tensor labels agree except on the first slot, proxy for all even g >= 4.
    groups=0
    for i,j,k in product((1,-1),repeat=3):
        d=col(0,1)
        dp=col(1,-1)
        for s in (i,j,k):
            v=col(0,1) if s==1 else col(1,-1)
            d,dp=kron(d,v),kron(dp,v)
        norm,ip=mm(t(d),d)[0][0],mm(t(d),dp)[0][0]
        lam=Q(ip,norm)
        r=add(dp,scale(-lam,d))
        assert ip and any(v[0] for v in r) and mm(t(d),r)==[[0]]
        # In the basis a,b,c, cup(a,b)=norm, cup(c,b)=ip.
        J_a=[[0,norm,0],[0,0,0],[0,0,0]]
        J_c=[[0,0,0],[0,0,0],[0,ip,0]]
        s,t0=Q(2,7),Q(-1,3)
        ratio=-t0*lam*lam/s
        u,v=ratio.numerator,ratio.denominator
        Pr=mul(plus(J_a,s*u),plus(J_c,t0*v))
        expected=plus(mm(col(-lam,0,1),[[0,norm,0]]),v*t0*lam)
        assert Pr==expected and Pr!=eye(3)
        groups+=1
    print("radical element, labels in genus four:",groups,"PASS")
if __name__=="__main__":
    ops()
    basis()
