"""Universal next-order identities at l=2p, in the original characteristic-two rows."""
from vertical_third import coeffs
from vertical_next import plus, product, coefficient, divide
from schubert_direction import one, zero, var


def main():
    A=[one,zero]+[var(f"A{i}") for i in range(2,30)]
    for i in (21,22,23,25,26,27,29):
        A[i]=zero
    x,r,y,U,V,xi,z0,M,aa=map(var,("ratio","r","y","U","V","xi","z0","M","aa"))
    A[3]=A[2]*x
    s=A[2]+x.sq(); t=A[3]; h2=x.sq(); h1=zero
    W=A[5]+A[3]*x.sq()
    base=[one,zero,s,t,r,W,zero,zero,zero,z0,zero,zero,zero]
    E=coeffs(coeffs(A,base),base)
    c=E[:9][::-1]
    g=plus(product(c,[zero,h1,h2,zero,one]),base[::-1])
    k=lambda i: g[i]+c[i]*g[8]
    K=k(5)+x*k(6)
    # The capital M stands for the pole variable m itself here.
    n=x*M+xi; h=y*M.sq()
    u0=y.sq()*M*M.sq()+U*M.sq()
    j0=(xi+K)*y.sq()*M.sq()+V*M
    d=base[:]
    d[6:12]=[M,n,h,z0+h1*M+h2*n,u0+h*h2,x*u0+j0+h*h1]
    S=coeffs(A,d)
    row6=S[26]+h2*S[24]
    row5=S[27]+h1*S[24]+x*row6
    assert not any(term.count("M")>6 for term in row6)
    assert not any(term.count("M")>5 for term in row5)
    assert coefficient(row6,"M",6)==y.sq()*(U+A[2]*y+y.sq()*k(6))
    assert coefficient(row5,"M",5)==y.sq()*(V+x*x.sq().sq())
    # Direct construction of B1. The remaining affine slope must not
    # depend on r or z0 (which contains the independent A13).
    dz=base[:];dz[6:8]=[M,n];dz[9]=z0+h1*M+h2*n
    ez=coeffs(coeffs(A,dz),dz)
    B=[sum((dz[j]*ez[20-i-j] for j in range(12-i)),zero) for i in range(12)]
    J,rem=divide(product(c,c),dz[::-1])
    small=[zero,B[9]+aa*rem[9],B[10]+aa*rem[10]]
    B1=plus(plus(plus(B,product([aa],rem)),product(c,small)),
            plus(product([aa],product(J,small)),product([aa*aa*aa],product(J,J))))
    low=lambda i:B1[i]+c[i]*B1[8]
    L=coefficient(low(5)+x*low(6),"M",1)
    assert L==E[9]+aa*(x*x.sq().sq()+W)
    print("Row 6 order 6 and row 5+x*6 order 5 verified symbolically.")
    print("The affine recovery slope is b+a0*(x^5+W), forcing a0^2*y^2=1.")


def weights():
    """Uniform Newton bounds when 0<v(y)<v(m^-1)/2."""
    A=[one,zero]+[var(f"P{i}") for i in range(2,30)]
    for i in (21,22,23,25,26,27,29):
        A[i]=zero
    x,r,m,y,U,V,xi,z0,ds,phi=map(var,("x","r","m","y","U","V","xi","z0","ds","phi"))
    A[3]=A[2]*x
    s=A[2]+x.sq()+ds; t=A[3]+x*ds+phi
    h2,h1=s+A[2],t+A[3]
    delta=A[5]+A[3]*s+A[2]*t
    base=[one,zero,s,t,r,delta,zero,zero,zero,z0,zero,zero,zero]
    c=coeffs(coeffs(A,base),base)[:9][::-1]
    cap=plus(product(c,[zero,h1,h2,zero,one]),base[::-1])
    k=lambda i:cap[i]+c[i]*cap[8]
    J=xi+k(5)+x*k(6)
    d=base[:]; n=x*m+xi; h=y*m.sq()
    u0=y.sq()*m*m.sq()+U*m.sq()
    d[6:12]=[m,n,h,z0+h1*m+h2*n,u0+h*h2,x*u0+J*y.sq()*m.sq()+V*m+h*h1]
    S=coeffs(A,d)
    r6=S[26]+h2*S[24]
    r5=S[27]+h1*S[24]+x*r6
    # For b=max(0,pole(U)), 0<=b<=2, a monomial's pole bound
    # is affine in b. Endpoint checks suffice for the whole interval.
    for b in (0,2):
        weight={"y":-1,"xi":2,"U":b,"V":2+b}
        for f,bounds in [(r6,[6,4,4+2*b,2+b,2*b,2*b]),
                         (r5,[6,6+b,4+2*b,2+b,2+2*b])]:
            for j,ceiling in enumerate(bounds):
                assert all(sum(weight.get(g,0) for g in term)<=ceiling
                           for term in coefficient(f,"m",j))
    top6=coefficient(r6,"m",6)+y.sq()*U
    assert all(term.count("y")>=3 for term in top6)
    top5=coefficient(r5,"m",5)+y.sq()*V
    assert all(term.count("y")>=2 and not any(q in term for q in ("xi","U","V"))
               for term in top5)
    must_vanish=coefficient(r5,"m",6)
    assert all(term.count("y")>=4 and any(q in term for q in ("ds","phi"))
               for term in must_vanish)
    assert all(q.count("m")<=6 for q in r6|r5)
    print("All normalized m-lower coefficients obey both endpoint support bounds.")


if __name__=="__main__":
    main()
    weights()
