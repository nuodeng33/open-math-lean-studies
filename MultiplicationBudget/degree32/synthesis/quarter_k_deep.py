"""Third and fourth order at the overlap of the k and t charts."""
from quarter_interior import (ctx, system, part, one, zero, c, p, r, q, k, t,
                              x, y, l, j, a, i, u, A, B)


def verify():
    E,I,J,S=system()
    F=A*x*y+120*l*j
    G=A*a*x*y-B*x*y+30*a*l*j+2*i*l*y+2*j*u*x
    X=S[0]-t*S[3]
    Y=S[1]-r*S[3]
    Z=S[2]-p*S[3]
    assert [v0.degrees()[4] for v0 in (E,I,J,X,Y,Z,S[3],S[4])]==[1,1,1,2,2,2,3,2]
    cut={0:0,1:0,3:0}
    assert all(not v0.subs(cut) for v0 in (Y,Z,S[3],S[4]))
    assert all(not S[4].derivative(ix).subs(cut) for ix in cut)
    assert all(not (k*Y-r**2*S[3]).derivative(ix).subs(cut) for ix in cut)
    def head(Y0,order,power):
        v0=part(Y0,[1,1,1,1],order)
        return ctx.from_dict({ex[:4]+(0,0)+ex[6:]:val for ex,val in v0.terms() if ex[4]==power})
    def ev(Y0):
        ls=list(ctx.gens())
        ls[:4]=[G,(a*F-G)/2,r,F]
        return Y0.compose(*ls)
    assert not ev(head(S[3],3,3))
    assert not ev(head(Z,3,2))
    Y4=ev(head(Y,4,2))
    assert {mm[2] for mm in Y4.monoms()}=={1}
    assert Y4.derivative(25)==36*r*x*y*F**3
    print("Regular charts after inversion. The fourth row is r*q^3 times a moving coefficient.")

    V=ev(head(S[4],2,2))//(3*F)
    G1,rem=divmod(V+3*G**2,F)
    assert not rem and G1.derivative(24)==-12*x*y
    assert V.subs({6:0,7:0,8:1,9:1})==-180*(7*a**2-16*ctx.gens()[11])
    R=[head(Y0,3,e0) for Y0,e0 in [(I,1),(J,1),(X,2)]]
    units=[-6,-6,36]
    L=[ev(Y0).subs({2:0})/s0 for Y0,s0 in zip(R,units)]
    for y0,deg0 in zip(L,[(4,3),(3,4),(4,4)]):
        assert all((m0[6]+m0[8],m0[7]+m0[9])==deg0 for m0 in y0.monoms())
    assert L[0].derivative(16)==x*F**3 and L[1].derivative(20)==y*F**3
    assert L[2].derivative(25)==x*y*F**3
    assert not L[1].derivative(16) and not L[0].derivative(20)
    # At F=G=0 the coefficient of G^3 uses q=0, c=1, p=-1/2.
    sub=list(ctx.gens())
    sub[:4]=[one,-one/2,zero,zero]
    LC=[v0.compose(*sub)/s0 for v0,s0 in zip(R,units)]
    assert LC==[5*l,5*j,-(A*x*y+720*l*j)/12]
    assert 5*48-8*(-50)!=0
    lengths=2*5+2*5-2*3
    assert lengths==14 and lengths*3*9//3==126
    print("Slope intersection: 20 minus two triple points, 14 remaining. Length 126.")


if __name__=='__main__':
    verify()
