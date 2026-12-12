"""An apparent family at infinity fails at the first nonzero perturbation."""
from sympy import Matrix, Rational, div, expand, symbols
from eighth_infinity import z, c, k, p, r, t, bc, bd
from eighth_cubic import W, M3, v0, f, n, m, d6, d5
from eighth_block import mix


def leading_block():
    es={c:1,p:0,r:0}
    N,G,E,Y,J=[tuple(expand(u.subs(es)).coeff(i) for u in v0) for i in (n,m,f,d6,d5)]
    assert M3.subs(es)==Matrix([[0,0,0,0,0],[-2*t,0,0,0,t],[1,5-3*k,8,k-2,-1]])
    L=tuple(2*j+e for j,e in zip(J,E))
    ker=tuple(8*i-(5-3*k)*j for i,j in zip(N,G))
    cols=[mix(ker,v) for v in (N,G,Y,L)]+[bc+z*bd,bd]
    data=Matrix([[expand(v.subs(es)).coeff(z,i) for v in cols] for i in range(7)])
    H=Matrix([[5-3*k,8,k-2,-1,0,0]]).col_join(data)
    assert H[:6,:].det(method='domain-ge')==expand(49152*t**3*(1-k))
    U=H.subs(k,1)
    assert U.extract([0,1,2,3,5],range(5)).det(method='domain-ge')==-9216*t**3
    assert U*Matrix([8,1,24,0,60,-24])==Matrix([0]*6+[-96,240])
    print("Only k=1 survives. Both mixed high rows survive and the other direction has d5=0.")


def transverse_system():
    h,w,v=symbols("h w v")
    f1,f2,n1,n2,m1,m2=symbols("f1 f2 n1 n2 m1 m2")
    variables=[p,r,k,f1,n1,m1,f2,n2,m2,h,w,v]
    cut={k:1,p:0,r:0,n1:Rational(1,3),n2:-2,
         m1:Rational(1,24),m2:Rational(1,2),f1:0,f2:0,
         h:Rational(-5,8),w:Rational(1,4),v:Rational(-5,2)}
    es1={f:f1,n:n1,m:m1,d6:1,d5:0,c:1}
    es2={f:f2,n:n2,m:m2,d6:0,d5:0,c:1}
    V1,V2=[tuple(u.subs(q) for u in v0) for q in (es1,es2)]
    mixed=expand((mix(V1,V2)+h*(bc+z*bd)+w*bd-v*z**6-z**5).subs(c,1))
    rows=Matrix([g.subs(q) for q in (es1,es2) for g in W]+[mixed.coeff(z,i) for i in range(7)])
    assert rows.subs(cut).is_zero_matrix
    jac=rows.jacobian(variables).subs(cut)
    assert jac[0,:].is_zero_matrix
    assert jac[1:,:].det(method="domain-ge")==-147456*t**6
    print("Transverse determinant -147456*t^6. The omitted remainder row has zero gradient.")


def obstruction():
    A,B,H,V=symbols("A B H V")
    D=z**3+t
    Q1,R1=div(A*z**7+B*z**6,D,z)
    assert R1.coeff(z,2)==0
    L1=z**2/24+z/3
    rem1=div(expand(L1*Q1-H*z**5-V*z**4),D,z)[1]
    assert expand(rem1.coeff(z,1)-t*(V-2*B/3))==0
    print("The next linear remainder is t*(V-2B/3), nonzero on independent labels.")


if __name__=="__main__":
    leading_block()
    transverse_system()
    obstruction()
