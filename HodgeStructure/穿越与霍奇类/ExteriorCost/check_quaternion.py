"""Exact finite Q(i) matrices over Q pairs encoded as real regular 2x2 matrices."""
from fractions import Fraction as Q
from itertools import product
from review_handle import t,mm,add,scale,kron,eye,zero,eig,D,X

def mul(*args):
    P=args[0]
    for M in args[1:]:
        P=mm(P,M)
    return P
def minus(A,B):
    return add(A,scale(-1,B))
def dagger(M):
    # complex bilinear transpose, not conjugate transpose
    K=kron(eye(len(M)//2),D)
    return mul(K,t(M),K)
def main():
    W=[[0,1],[-1,0]]
    A=kron(D,W)
    B=kron(W,eye(2))
    J=B
    I=eye(4)
    C=scale(Q(-1,2),mm(minus(I,A),add(I,B)))
    BC=mm(B,C)
    assert add(C,BC)==minus(A,B)
    assert minus(C,BC)==minus(mm(A,B),I)
    assert add(mm(add(I,A),C),add(I,B))==zero(4,4)
    assert all(mm(R,R)==scale(-1,I) for R in [A,B])
    assert mul(dagger(A),B,A)==B and mul(dagger(B),B,B)==B
    n=0
    for R,P in ((A,I),(B,C),(scale(-1,A),A),(scale(-1,B),BC)):
        for T in (mm(D,X),mm(X,D)):
            # for convenience positive coordinates come first
            Om=kron(eye(2),J)
            N=kron(eye(2),minus(I,R))
            U=kron(eye(2),P)
            for s in (-1,1):
                G=scale(s,kron(T,R))
                F=eig(G,1)
                assert mm(G,G)==eye(8)
                assert mul(dagger(F),Om)==mul(Om,F)
                Qactual=mul(dagger(N),dagger(F),Om,F,U)
                Qsum=kron(eye(2),mul(J,add(I,R),P))
                Qdif=kron(T,mul(J,minus(R,I),P))
                assert scale(2,Qactual)==add(Qsum,scale(s,Qdif))
                n+=1
    print("Local residual C, reversed endpoints, complementary sign and slopes:",n,"PASS")
    # In the Weyl basis I,A,B,AB (anti-commutation and diagonal vs off diagonal).
    # C=(A-B-I+AB)/2, BC=(A-B+I-AB)/2, so 4*C and 4*BC never needed.
    for a,b in product((-1,1),repeat=2):
        P=I if a==1 else A
        M=C if b==1 else BC
        assert {str(P),str(mm(scale(a,A),P))}=={str(I),str(A)}
        assert {str(M),str(mm(scale(b,B),M))}=={str(C),str(BC)}
    for h in (-2,-1,0,1,2):
        assert Q(h*h*(4-h*h),3)==int(abs(h)==1)
    print("Orientation-independent Weyl basis and cross-block ad filter: PASS")
if __name__=="__main__":
    main()
