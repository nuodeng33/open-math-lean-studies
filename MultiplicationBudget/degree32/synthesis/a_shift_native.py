"""Verify the change of coordinates on actual rational ordered A shapes."""
from fractions import Fraction as QQ
from flint import fmpq
from a_prefix_inverse import PrefixInverse, add, coef, mul, scale, monic, src, square
from a_shift_high import ee, twin


def witness(j):
    def q(i):
        return QQ((j*j+(i+1)*j+3*i*i+5*i+3)%17-8)
    a,b,c,d,f=[q(i) for i in range(5)]
    h=c+a*f+b*d-2*a*b
    C=monic(8,{6:a,5:b,3:c})
    T=monic(12,{10:d,9:f,7:h,6:q(5),5:q(6),3:q(7)})
    L=monic(4,{2:q(8),1:q(9)})
    omega=q(10)
    t0=add(T,scale(omega,C),[0,q(11),q(12),0,q(13)])
    M=add(mul(t0,L),scale(q(14),T),scale(q(15),C),[q(16),q(17),q(18),0,q(19)])
    a0=q(20) or QQ(1)
    b0=q(21)
    U=add(scale(a0,T),scale(b0,C),[0,q(22),q(23),0,q(24)])
    P=add(square(M),scale(-1,square(U)),scale(q(25),T),scale(q(26),C),
          [q(27),q(28),q(29),0,q(30)])
    S=list(reversed(src.ssqrt(src.reverse_series(P,32,17))[:17]))
    R=add(P,scale(-1,square(S)))
    D=src.divide(S,L)[0]
    Z=src.divide(S,square(L))[0]
    K=a0**2
    J=a0*b0
    V=J-K*omega
    l=K*coef(D,8)-J
    u=V*(a-coef(Z,6))
    w=V*(b-coef(Z,5))
    g=K*a0*coef(U,4)
    for i in [6,5,3]:
        assert coef(T,i)==coef(D,i)-coef(D,8)*coef(Z,i)-omega*(coef(C,i)-coef(Z,i))
    vals=[K,u,w,l,g,L[1],L[2],*S[:15],*(coef(R,i) for i in range(3,16))]
    point={ii:fmpq(str(x)) for ii,x in enumerate(vals)}
    assert len(vals)==35 and all(not pp.subs(point) for pp in [*ee,twin])
    if V and u and w:
        # The Laurent inverse also checks the two rational guard values.
        hp=c-a*(f-b)-b*(d-a)+2*(d-a)*(f-b)
        hl=c-a*L[1]-b*L[2]+2*L[1]*L[2]
        if hp and hl:
            inv=PrefixInverse(P,(a,b,d,f,omega))
            assert inv.cubic(K)==0 and not any(inv.low(K,g/K)[0])
            return True
    return False


if __name__=="__main__":
    count=sum(witness(j) for j in range(17))
    assert count==16
    print("17 rational A tests at seven rows and the complementary row;",count,"guarded Laurent inverses.")
