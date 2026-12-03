"""Real sign crossing test in the native pair-of-twelves chart."""
from fractions import Fraction as Q
from h_zero import rational_triple_pole
from bc_common import src


def native(x):
    A,B,chi,k,l,g6,g5,g3=x[:8]
    E=[[1],[0,1],[0,0,1],[0,0,0,0,1]]
    H=[0,0,0,chi,0,B,A,0,1]
    T=[0,0,0,g3,0,g5,g6,chi+A*l+B*k,0,B+l,A+k,0,1]
    add,mul,sc=src.add,src.mul,src.scale
    comb=lambda weights,basis:add(*[sc(a,p) for a,p in zip(weights,basis)])
    C=add(H,comb(x[8:12],E))
    W=[H]+E
    M=add(T,comb(x[12:17],W))
    U=comb(x[17:22],W)
    S,R=comb(x[22:26],E),comb(x[26:30],E)
    return add(mul(C,add(mul(M,M),sc(-1,mul(U,U)))),mul(S,add(M,U)),sc(x[-1],C),R)


def first_order(x,j,p):
    y=list(x)
    y[j]+=p
    f,g=native(x),native(y)
    return [(g[k]-f[k])//p % p for k in range(31)]


def main():
    p=101
    x=[(n*n+5*n+7)%19-9 for n in range(31)]
    tested=(8,11,17)  # octic constant, quartic coefficient, oriented half-difference
    for j in tested:
        x[j]=0
    A,B,chi,k,l=x[:5]
    assert chi-A*l-B*k+2*k*l==-51
    f=native(x)
    assert (f[30],f[29],f[27],f[3],f[10])==(0,4,27,488,4339)
    jac=[first_order(x,k,p) for k in range(31)]
    assert src.det_mod(jac,p)[0]==51
    for j,expected in zip(tested,(41,5,10)):
        # Transposing both matrices leaves the determinant unchanged.
        local=[[row[i] for i in range(31) if i!=10] for k,row in enumerate(jac) if k!=j]
        assert src.det_mod(local,p)[0]==expected
    h1,s,q=rational_triple_pole()
    def fp(a):
        return a.numerator*pow(a.denominator,-1,p)%p
    assert tuple(map(fp,(h1,s,q)))==(88,26,81)
    print("Simultaneous s=t=q=0: full native derivative 51, frozen cofactors 41,5,10 modulo 101.")
    print("Rational cubic pole: the leading prefix determinant is 88 modulo 101, so h has exact order one generically.")


if __name__=="__main__":
    main()
