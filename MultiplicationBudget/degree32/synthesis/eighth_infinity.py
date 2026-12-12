"""Count every invertible leading 8 by 8 matrix over a diverging core."""
from sympy import symbols,Poly,Matrix,Rational,expand,div,factor,resultant, cancel, fraction,gcd

z,c,k,p,r,t,w=symbols('z c k p r t w')
C=z**2+c*z+k
D=z**3+p*z**2+r*z+t
Q,rem=div(z**8,D,z)
beta=rem.coeff(z,2)
a=-2*p-c
U,V=div(expand(Q-C*D-a*C*C),C,z)
bc=expand(D*(D+2*a*C+U)+beta)
bd=expand(C*D+Q)
R=expand(bc+(z+w)*bd)
columns=(z*bc,bc,z**2*bd,z*bd,bd,D*C,D,1)
M=Matrix([[expand(ell).coeff(z,j) for ell in columns] for j in range(8)])
G=(64*p**11 + 480*p**10 + 1648*p**9 + 3452*p**8 + 4892*p**7
   +4864*p**6 +3392*p**5 +1605*p**4 +483*p**3 +96*p**2 +14*p+1)

def small_charts():
    # If the z^6 target is zero, bd must be pure. Read the first rows.
    assert bd.coeff(z,4)==c
    assert expand(bd.coeff(z,3).subs(c,0))==p**2+k
    pure=expand(bd.subs({c:0,k:-p**2}))
    assert pure.coeff(z,2)==2*p*r-2*p**3
    assert expand(pure.coeff(z,1).subs(r,p**2))==2*p*t-2*p**4
    assert expand(pure.coeff(z,0).subs({r:p**2,t:p**3}))==-2*p**5
    assert expand(pure.coeff(z,1).subs(p,0))==r**2
    assert R.coeff(z,4)==-2*c*p+c*w-p**2
    B=expand(R.subs({c:0,p:0}))
    assert B.coeff(z,3)==k*w
    assert B.coeff(z,1)==k*r*w+r**2*w
    assert B.coeff(z,0)==k*t*w-r**3+2*r*t*w
    assert M.subs({c:0,p:0,r:0}).det()==0
    assert R.coeff(z,5)==-c-2*p+2*w

def eliminate():
    B=expand(R.subs({c:1,w:2*p+p**2}))
    K=p**2+p+1
    assert B.coeff(z,3).diff(k)==expand(K)
    assert div(B.coeff(z,3).subs(k,0),K,p)[1]==1
    kval=-B.coeff(z,3).subs(k,0)/K
    T=cancel(B.coeff(z,2).subs(k,kval))
    assert expand(T.diff(t))==-2*p-1 and T.subs(p,Rational(-1,2))==Rational(-1,16)
    tval=cancel(T.subs(t,0)/(2*p+1))
    subs={k:kval,t:tval}
    rows=[fraction(cancel(B.coeff(z,i).subs(subs))) for i in (1,0)]
    for num,den in rows:
        assert not den.has(r) and not cancel((2*p+1)**3*K**3/den).as_numer_denom()[1].has(p)
    E,F=[x[0] for x in rows]
    assert Poly(E,r).degree()==2 and Poly(F,r).degree()==3
    assert expand(Poly(E,r).LC()) in (K,-K)
    res=Poly(resultant(E,F,r),p)
    assert res.monic()==Poly(p**10*(p+1)**4*G,p).monic()
    assert Poly(G,p,modulus=7).is_irreducible
    assert Poly(G,p).count_roots()==3
    assert gcd(G,K*(2*p+1)*(2*p**2+2*p-1))==1
    for value,expected in [(0,r**2),(-1,r)]:
        assert Poly(gcd(E.subs(p,value),F.subs(p,value)),r).monic()==Poly(expected,r).monic()
    return subs,E,F

def main():
    small_charts()
    sub,E,F=eliminate()
    for value,det0 in [(0,0),(-1,8)]:
        cut={p:value,r:0}
        k0,t0=[sub[x].subs(cut) for x in (k,t)]
        assert M.subs({**cut,c:1,k:k0,t:t0}).det()==det0
    # Coprime with E even before imposing F.
    determinant=M.subs(c,1).det(method="domain-ge")
    num=cancel(determinant.subs(sub)).as_numer_denom()[0]
    assert gcd(G,resultant(E,num,r))==1
    print("Invertible infinity charts: a length-four point and one irreducible simple degree-eleven point.")
    print("Three of the eleven embeddings are real. Total invertible length 15, odd.")


if __name__=='__main__':
    main()
