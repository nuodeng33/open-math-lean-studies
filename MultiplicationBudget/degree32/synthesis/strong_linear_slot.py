"""The first two nonzero odd rows when the octic linear coefficient dominates its first odd scale."""
from sextic_resonance import one,zero,q,series,multiply,add,scale,quotient,remainder


def main():
    C=[one,zero,one,zero,zero,zero,zero,one,zero]
    Y=[one]+[zero]*32
    W=series(series(Y,C,17),[],17,sqrt=True)
    H=series(multiply(C,C,17),W,17)
    T=series(W,C,17);J=series(C,W,17)
    assert W[13]==35*one/32 and (-T[9]+T[6]*J[3]+T[7]*J[2])/2==-3*one
    assert H[9]-H[6]*J[3]-H[7]*J[2]==0
    y1,z1=-H[6]/2,-H[7]/2
    assert y1==-5*one/32 and z1==-5*one/4
    D=add(W[:13][::-1],scale(q,C[::-1]),scale(q*q/2,H[:5][::-1]))
    target=Y[::-1]
    V=quotient(target,multiply(D,D,24));M=quotient(D,V)
    JJ=quotient(remainder(target,multiply(D,D,24)),D)
    assert JJ[9]==-5*q
    # Ninth and seventh slots are quadratic in u and affine in c.
    # The sixth slot has degree <=3 in u and is affine in c.
    for u in (0,1,-1,2,3):
        for c in (0,1,2):
            dd=add(D,scale(u*q*q,M),[c*q**3,q*z1,q*y1])
            n=remainder(target,dd)
            n=add(n,scale(-n[8],V))
            for j,k,p in [(9,4,(12*u*u+36*u-3+20*c)*one/8),
                          (7,4,(-36*u*u+36*u-15+20*c)*one/8),
                          (6,6,(4*u**3-7*u-4*c+1)*one),
                          (11,3,zero),
                          (5,5,(84*u*u-44*u+(48*u-8)*c+1)*one/16)]:
                f=n[j]
                assert not f or (f.denom.degree()==0 and f.numer.degree()<=k)
                assert one*(f.numer.get((k,),0)/f.denom.LC)==p
    print("The next eleventh coefficient vanishes identically; ninth, fifth and sixth slots are incompatible.")
    print("Three leading native rows imply 4u^2+1=0 and 4u+1=0 on the strong linear-slot chart.")


if __name__=="__main__":
    main()
