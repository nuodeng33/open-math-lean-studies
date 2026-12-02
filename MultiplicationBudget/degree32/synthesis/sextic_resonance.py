"""Next ninth-slot coefficient at the formerly exceptional B/Y29=1/4 ray."""
from dominant_octic_head import F,q,one,zero,add,scale,series,multiply,remainder,pair


def quotient(f,d):
    f=f[:]
    n=len(d)-1
    assert d[-1]==one and n%2==0
    out=[zero]*(len(f)-n)
    for i in reversed(range(len(out))):
        out[i]=f[n+i]
        for j,c in enumerate(d):
            f[i+j]-=pair(out[i],c,i,j)
    return out


def main():
    Y=[one,zero,zero,one]+[zero]*29
    C=[one,zero,one,one/4,zero,one/8,zero,zero,zero]
    W=series(series(Y,C,17),[],17,sqrt=True)
    H=series(multiply(C,C,17),W,17)
    T=series(W,C,17)
    J=series(C,W,17)
    assert W[13]==63*one/1024
    a2=-W[14]-q*q*H[6]/2
    a1=-W[15]-q*q*H[7]/2
    phi=W[17]+q*q*H[9]/2+a2*J[3]+a1*J[2]
    sigma=(-T[9]+T[6]*J[3]+T[7]*J[2])/2
    assert sigma==-5*one/16
    assert one*(phi.numer.get((2,),0)/phi.denom.LC)==-sigma/2
    y1,z1=-H[6]/2+T[6]/4,-H[7]/2+T[7]/4
    assert y1==-45*one/64 and z1==15*one/256
    D=add(W[:13][::-1],scale(q,C[::-1]),scale(q*q/2,H[:5][::-1]))
    target=Y[::-1]
    V=quotient(target,multiply(D,D,24))
    M=quotient(D,V)
    assert M==[3*q+15*one/8,one/8,-3*one/2,zero,one]
    Jfull=quotient(remainder(target,multiply(D,D,24)),D)
    assert Jfull[7]==(1024*q*q-160*q+63)/512
    for u in (0,1,-1,2):
        c=(1-10*u)*one/4
        actual=add(D,scale(u*q*q,M),[q**3*c,q*z1,q*y1])
        f=remainder(target,actual)[9]
        assert f.denom.degree()==0 and f.numer.degree()<=4
        assert one*(f.numer.get((4,),0)/f.denom.LC)==(120*u*u-150*u+151)*one/512
    # In this slot the true degree in the two free shifts is at most two,
    # including the constant shift after the linear substitution above.
    print("At B/Y29=1/4: t/q^2 -> 1/2, next ninth row times 512 is 120U^2-150U+151.")
    print("It has no common root with U(4U^2+3).")


if __name__=="__main__":
    main()
