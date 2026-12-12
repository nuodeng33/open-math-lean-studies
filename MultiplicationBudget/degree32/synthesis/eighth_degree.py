"""The balanced sign in the two-direction jet has exact degree nine."""
from sympy import symbols, Matrix, Poly, expand, cancel
q,r,k,n,a,b,c,u,v,h=symbols('q r k n a b c u v h')
C=q+k; L=q+r; T=q+a-r-k; S=q**2+(a-r)*q+b-r*(a-r)
B=q*L*T+c-r*(b-r*(a-r)); G=S+C*L
j=u-2*n
col=[
(B,n*q*(L+T)),
(q*G,q*(j*(L+T)+2*n*C)),
(G,j*(L+T)+2*n*C),
(L*C,j*L+n*C),
(L,n),
(0,G)]
A=Matrix([[expand(f).coeff(q,i) for f,g in col] for i in range(4)]+[[expand(g).coeff(q,i) for f,g in col] for i in range(3)])
D=2*a*u-3*v; H=3*h-b*u+D*r
K=a*h+D*r*(a-r)+(v-a*u)*b
S=3*r**2-2*a*r+b
N=h+u*r**2-v*r


def check():
    assert expand(3*K-a*H+D*S)==0
    assert expand(3*N-u*S-H)==0
    minors=[]
    for idx in range(7):
        minor=(-1)**idx*A[[j for j in range(7) if j!=idx],:].det(method="domain-ge")
        P=Poly(minor,r,k,n)
        assert P.degree(k)<=2 and P.degree(n)<=2
        for (R,T),coeff in Poly(minor,r,k).terms():
            assert R+T<=5
            if T==2 or R+T==5:
                assert expand(coeff.subs(n,u/3))==0
        minors.append(minor)
    print("All seven signed minors: simple H pole, at most double S pole, infinity order at most four.")
    return minors

def sample(minors):
    from quarter_jet import jac,forward
    from functools import reduce
    par={a:17,b:74,c:99,u:49,v:546,h:1162}
    fixed=[1,0,0,4,0,0,0,8,0,10,11,12,0,0,15,0,17,0,0,0,21,22,0,24,0,26,27,28,0,0,31]
    assert jac(fixed,101)[0]==20
    targets=forward(fixed)
    assert targets[:2]==[[23,0,99,0,74,0,17,0,1],[186,0,1162,0,546,0,49,0]]
    y=targets[2][1::2]+targets[3][1::2]
    assert y==[1138,2311,863,70,10485,15646,2346]
    guard=Poly((S*H).subs(par),r)
    assert guard.degree()==3 and guard.discriminant()!=0
    cols=[]
    for minor in minors:
        f=cancel((H*S**2).subs(par)*minor.subs(par).subs({k:(K/H).subs(par),n:(N/S).subs(par)}))
        cols.append(Poly(f,r,domain='QQ'))
    assert [f.degree() for f in cols]==[6,8,8,9,8,8,9]
    assert reduce(lambda x,y:x.gcd(y),cols).degree()==0
    polynomial=sum((w*c for w,c in zip(y,cols)), Poly(0,r,domain='QQ'))
    assert polynomial.degree()==9 and polynomial.eval(4)==0
    assert polynomial.discriminant()%101==77 and polynomial.gcd(guard).degree()==0
    assert polynomial.gcd(cols[0]).degree()==0
    assert polynomial.primitive()[1].all_coeffs()==[2718,-138973,3066124,-38320540,299224402,
                                                  -1515888120,4991054512,-10318384528,
                                                  12178714008,-6265837920]
    print("Genuine degree 9, discriminant mod 101 = 77, full 31-row determinant = 20.")
    return cols


if __name__=='__main__':
    sample(check())
