"""Exact compressed singular matrix and parity of all nonaxial rank-one remainders."""
from functools import lru_cache
from itertools import combinations

from flint import fmpq_mpoly_ctx, fmpq, nmod_poly
from sympy import Matrix, Poly, Rational, div, expand, groebner, rem, symbols

from eighth_infinity import Q, D, C, U, a, bc, bd, beta, z, p, r, t, c, k
from eighth_block import mix

# The leading row sets x = -2m. Two nonconstant remainder rows and
# the last quotient row are the only constraints after triangular recovery.

f,n,m,d6,d5=symbols("f n m d6 d5")
x=-2*m
du=m*z**2+n*z+f
y=d6*z**6+d5*z**5
Qi,Rem=div(expand(y-Q*du),D,z)
P=expand(D+2*a*C+U)
j=expand(Qi-C*du-x*z*P).coeff(z,3)
u=expand(Qi-C*du-(x*z+j)*P).coeff(z,2)
F=expand(Qi-C*du-(x*z+j)*P-u*C).coeff(z,1)
W=[expand(-Rem+beta*x*z).coeff(z,i) for i in [1,2]]+[F]
M3=Matrix([[eq.coeff(X) for X in (f,n,m,d6,d5)] for eq in W])
K=M3[:,:3];B=K[:2,:]

R6=12*r**6-48*r**5+95*r**4-104*r**3+78*r**2-36*r+7
R=3*r**3-6*r**2+9*r-4
t3=-r**2/2+2*r-Rational(5,6)
k3=(5*c**2+2*c-1)/3


def red(Y):
    return rem(expand(Y.subs(p,1).subs(t,t3)),R,r)
F3=red(K[2,2].subs(k,k3))
b=M3.applyfunc(red)


def rd(Y):
    return red(rem(red(Y.subs(k,k3)),F3,c))
v0=(x,j,m,n,f,u,expand(Qi-C*du-(x*z+j)*P-u*C).coeff(z,0),z*0)


def cubmat():
    N,L= [tuple(v.coeff(ii) for v in v0) for ii in [n,m]]
    Z=[mix(N,N),mix(N,L),mix(L,L),expand(bc+z*bd),bd]
    return Matrix([[y.coeff(z,i) for y in Z] for i in range(7)]).applyfunc(red)


def verify_rank():
                ker=B[0,:].cross(B[1,:])
                assert ker[1].subs(p,0)==-16*r**3*t
                assert ker[2].subs({p:0,t:0})==9*r**4
                G=groebner([v.subs(p,1) for v in ker],t,r,domain='QQ')
                assert G.reduce(expand(R*R6))[1]==0
                assert G.reduce(expand((t-t3)*R6))[1]==0
                assert Poly(R6,r,modulus=13).is_irreducible and Poly(R,r,modulus=13).is_irreducible
                assert b[:2,1:3].is_zero_matrix and b[0,0]==b[1,0]!=0
                assert red(b[:2,3:].det())!=0
                assert expand(F3)==expand(8*(c**3+c**2+c+1)-(3*c+6)*r)
                assert rd(b[:,[0,3,4]].det())!=0
                assert rd(cubmat()[:5,:].applyfunc(rd).det(method='domain-ge'))!=0
                print("Rank-one remainder away from p=r=0: sextic or cubic. Rank six excluded on the cubic.")


# Arithmetic in Q[r]/R, with c and k left indeterminate.
ctx=fmpq_mpoly_ctx.get(('r','c','k'))
R0,C0,K0=ctx.gens()


def pol(Y):
    return ctx.from_dict({mon:fmpq(int(q.p),int(q.q)) for mon,q in Poly(Y,r,c,k,domain='QQ').terms()})
L=pol(R)


def cast(Y):return pol(red(Y))


def det0(T):
    """Laplace expansion, reducing modulo R after each row."""
    size=len(T)
    @lru_cache(None)
    def d(S):
        if len(S)==1:return T[0][S[0]]
        return sum(((-1)**i*q*d(S[:i]+S[i+1:]) for i,j0 in enumerate(S) if (q:=T[len(S)-1][j0])),ctx.constant(0))%L
    return d(tuple(range(size)))*(-1)**(size*(size-1)//2)


def cup():
    """The extra row F and the mixed columns in the three-dimensional source."""
    W=b[:2,3:]
    u1,u2=[red(g) for g in -W.adjugate()*b[:2,0]]
    f0=red(W.det())
    def ww(a0,b0,c0,d0,e0):return red(a0*f0+d0*u1+e0*u2)
    A0,B0=b[2,1:3]
    F0=ww(*b[2,:])
    N0,M0=[tuple(v.coeff(ii) for v in v0) for ii in [n,m]]
    T0=tuple(ww(*[v.coeff(ii) for ii in [f,n,m,d6,d5]]) for v in v0)
    gen=[mix(N0,N0),mix(N0,M0),mix(M0,M0),mix(N0,T0),mix(M0,T0),expand(bc+z*bd),bd]
    A0,B0,F0=map(pol,[A0,B0,F0])
    zero=ctx.constant(0)
    out=[[A0,B0,F0,zero,zero]]
    for i in range(7):
        nn,nm,mm,nf,mf,l1,l2=[cast(v.coeff(z,i)) for v in gen]
        out.append([(B0*nn-A0*nm)%L,(B0*nm-A0*mm)%L,(B0*nf-A0*mf)%L,l1,l2])
    return out


def coeffs(X,idx=2):
    co=[{} for i in range(X.degrees()[idx]+1)]
    for mon,vv in X.terms():
        m0=list(mon);m0[idx]=0;co[mon[idx]][tuple(m0)]=vv
    return [ctx.from_dict(h) for h in co]


def resultant0(A,B,i=2):
    X=coeffs(A,i);Y=coeffs(B,i);s=len(X)-1;v=len(Y)-1
    a0=ctx.constant(0)
    return det0([[a0]*j+X+[a0]*(v-1-j) for j in range(v)]+[[a0]*j+Y+[a0]*(s-1-j) for j in range(s)])


def norm(Y):return Y.resultant(L,0)


def verify_minors():
    # Full-degree reduction of H is essential to the even-degree conclusion.
    T=cup()
    minors=[det0([T[i] for i in ix]) for ix in list(combinations(range(6),5))[:3]]
    assert [v.degrees() for v in minors]==[(2,13,4)]*3
    norms=[norm(resultant0(minors[0],v1)) for v1 in minors[1:]]
    assert [v.degrees()[1] for v in norms]==[186,186]
    J=norm(pol(F3))
    assert J.degrees()[1]==9 and all(q.denominator==1 for q in J.coeffs())
    assert Poly(sum(int(q)*c**i for (_,i,_),q in J.terms()),c,modulus=23).is_irreducible
    G=norms[0].gcd(norms[1])
    H,rr=divmod(G,J**4)
    assert not rr and H.degrees()==(0,78,0) and H.gcd(J).is_constant()
    H17=nmod_poly([int(v.numerator)*pow(int(v.denominator),-1,17)
                   for v in [q.coeffs()[0] if q else fmpq(0) for q in coeffs(H,1)]],17)
    assert H17.degree()==78 and sorted((q.degree(),e) for q,e in H17.factor()[1])==[(6,1),(72,1)]
    print("Norm degrees 186,186. Common degree 114 = 4*9+78. Mod 17 degrees 6 and 72.")


if __name__=="__main__":
    verify_rank()
    verify_minors()
