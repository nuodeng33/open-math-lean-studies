"""The c-pivot-zero complement of the regular rank-seven quartic Taylor test."""
from itertools import permutations
from flint import fmpq_poly
from quartic_scale_jet import base_model, coeff, determinant


def verify():
    ctx,mat,model=base_model()
    z,c,p,r,d=ctx.gens()
    minor=[row for i,row in enumerate(mat) if i!=2]
    co=[(-1)**j*determinant([row[:j]+row[j+1:] for row in minor]) for j in range(8)]
    mu=(15*co[0]-6*co[1])/4
    det=determinant(mat); T=det.derivative(1)
    # p=0: T=0 and det=0 force r=0 or (r,d)=(3,0).
    assert T.subs({2:0})==48*r**3*d
    assert det.subs({2:0,4:0})==24*r**4*(3-r)
    assert not mu.subs({2:0,3:0}) and not mu.subs({2:0,3:3,4:0})
    gens=list(ctx.gens());gens[3]=p*p*r;gens[4]=p**3*d
    normal=lambda q:q.compose(*gens)
    L=6*r**4-2*r**3*d-16*r**3+9*r*r*d+24*r*r-26*r*d-12*r+10*d*d+7*d+2
    G=9*r**4-24*r*r*d+6*r*r+12*r*d*d-8*r*d-4*r+12*d*d+1
    assert normal(T)==-24*p**9*L
    # This identity is polynomial at T=0. Its quotient introduces no
    # localization which could accidentally remove the very case at hand.
    normalized_det=normal(det)
    normalized_det/=p**min(e[2] for e in normalized_det.to_dict())
    assert not (normal(co[0])*12*p*L+G*normal(mu))%normalized_det
    H2=3*r*r+6*r-7;H3=3*r**3-6*r*r+9*r-4
    H6=12*r**6-48*r**5+95*r**4-104*r**3+78*r*r-36*r+7
    assert L.resultant(G,4)==4*H2*H3*H6
    assert all(len(f.factor()[1])==1 and f.factor()[1][0][1]==1 for f in (H2,H3,H6))
    d0=-r**2/2+2*r-ctx.constant(5)/6
    assert not L.compose(z,c,p,r,d0)%H3 and not G.compose(z,c,p,r,d0)%H3
    assert ((12*(r+1)*L-10*G).derivative(4)).gcd(H3).is_constant()
    gens[4]=p**3*d0
    def reduce(f):return f%H3
    def val(f):return reduce(f.compose(*gens))
    def multiply(x,y):return reduce(x*y)
    C,D,alpha,U,Bc,Bd=map(val,model)
    F=list(map(val,co));dm=val(mu)
    ck=F[0]*z+F[1];dk=F[2]*z*z+F[3]*z+F[4]
    H=reduce(C*dk**2+2*ck*D*dk+alpha*(D*ck**2+2*C*ck*dk)+D*ck*F[5]+
             dk*(ck*U+C*F[5]+F[6]))
    diff=(p+ctx.constant(1)/2)**2-ctx.constant(3)/4
    den=reduce(30*diff*F[0]**2+2*dm**2)
    mixed=reduce(((Bc+z*Bd)/3-z**6)*den-diff*(F[0]**2*(5*Bc-z*Bd)/2+2*H))
    mixed=reduce(mixed-coeff(ctx,mixed,0,5)*Bd/2)
    assert mixed.degrees()[0]==3
    rows=[]
    for j in range(4):
        f=coeff(ctx,mixed,0,j)
        rows.append(f/p**min(e[2] for e in f.to_dict()))
    def sylvester(a,b):
        A=[coeff(ctx,a,1,i) for i in range(int(a.degrees()[1])+1)]
        B=[coeff(ctx,b,1,i) for i in range(int(b.degrees()[1])+1)]
        m,n=len(A)-1,len(B)-1;zero=ctx.constant(0)
        matrix=[[zero]*i+A+[zero]*(n-i-1) for i in range(n)]
        matrix+=[[zero]*i+B+[zero]*(m-i-1) for i in range(m)]
        assert len(matrix)==4
        out=zero
        for pi in permutations(range(4)):
            term=ctx.constant(1)
            for i,j in enumerate(pi):term=multiply(term,matrix[i][j])
            out+=(-1)**sum(a>b for i,a in enumerate(pi) for b in pi[i+1:])*term
        return reduce(out)
    projections=[sylvester(rows[0],f) for f in rows[1:]]
    guard=dm/p**4
    phi=fmpq_poly([-4,9,-6,3])
    h=coeff(ctx,guard,2,int(guard.degrees()[2]))
    a=fmpq_poly([h.to_dict().get((0,0,0,i,0),0) for i in range(3)])
    assert a.gcd(phi).degree()==0
    inv=sum((v*r**i for i,v in enumerate(a.xgcd(phi)[1].coeffs())),ctx.constant(0))
    def div_guard(f):
        g=ctx.constant(0)
        while f and f.degrees()[2]>=guard.degrees()[2]:
            m=int(f.degrees()[2]);u=reduce(coeff(ctx,f,2,m)*inv)*p**(m-int(guard.degrees()[2]))
            f=reduce(f-u*guard);g+=u
        assert not f
        return g
    for j,f in enumerate(projections):
        for _ in range(4):f=div_guard(f)
        projections[j]=f.resultant(H3,3)
    gcd=projections[0].gcd(projections[1]).gcd(projections[2])
    expected=p**6*(2*p*p+2*p-1)**3
    assert gcd*expected.leading_coefficient()==expected*gcd.leading_coefficient()
    print("c-pivot zero: common candidate on the cubic has p=0 or (2p+1)^2=3.")


if __name__=='__main__':verify()
