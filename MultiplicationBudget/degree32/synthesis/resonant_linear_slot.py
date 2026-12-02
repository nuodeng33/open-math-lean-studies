"""The pole of q at B/Y29=1/4 with arbitrary bounded first-degree angle."""
from math import factorial
from sextic_resonance import one,zero,q,series,multiply,add,scale,quotient,remainder


def main():
    d=q
    C=[one,zero,one,one/4,zero,one/8,zero,d,zero]
    Y=[one,zero,zero,one]+[zero]*29
    W=series(series(Y,C,17),[],17,sqrt=True)
    H=series(multiply(C,C,17),W,17)
    T=series(W,C,17)
    J=series(C,W,17)
    sigma=(-T[9]+T[6]*J[3]+T[7]*J[2])/2
    p2=(H[9]-H[6]*J[3]-H[7]*J[2])/2
    assert W[13]==63*one/1024+35*d/32
    assert sigma==-(48*d+5)/16 and p2==5*one/32
    assert T[6]==-35*one/16 and T[7]==-3*d/2-15*one/64
    tau=-p2/sigma
    y1,z1=(-H[6]+tau*T[6])/2,(-H[7]+tau*T[7])/2
    samples=[]
    for i in range(8):
        a=i*one
        D=add(W[:13][::-1],scale(a,C[::-1]),scale(a*a/2,H[:5][::-1]))
        V=quotient(Y[::-1],multiply(D,D,24))
        actual=add(D,[a**3/4,a*z1,a*y1])
        n=remainder(Y[::-1],actual)
        samples.append([n[9],n[5]-n[8]*V[5]])
    coeffs=[]
    for vals,degree in zip(zip(*samples),(4,5)):
        row=list(vals)
        for _ in range(degree):
            row=[b-a for a,b in zip(row,row[1:])]
        assert all(v==row[0] for v in row)
        coeffs.append(row[0]/factorial(degree))
    first,second=coeffs
    assert first*(24576*d+2560)==6144*d*d+8608*d+755
    assert second*(49152*d+5120)==-3072*d*d-5120*d-525
    assert first.numer.gcd(second.numer).degree()==0
    print("Two native next-order rows have coprime quadratic numerators on the full finite linear-angle chart.")


if __name__=="__main__":
    main()
