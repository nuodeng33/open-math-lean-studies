"""Exact leading identities for the m,n,h infinity divisor.  Arithmetic is F2[variables]."""
from schubert_direction import var,zero,one,Poly
from vertical_next import coefficient,substitute,product,plus


def coeffs(a,d):
    out=[]
    for i,ai in enumerate(a):
        out.append(ai+sum((d[j]*out[i-j] for j in range(1,min(i,len(d)-1)+1)),zero))
    return out


def max_part(p, weights, ceiling):
    def w(m): return sum(weights.get(x,0) for x in m)
    assert all(w(m)<=ceiling for m in p)
    return Poly(m for m in p if w(m)==ceiling)


def run():
    A=[one,zero]+[var(f"A{i}") for i in range(2,30)]
    # All low targets set to zero in the intercept.
    for j in (21,22,23,25,26,27,29): A[j]=zero
    s,t,r,m,n,h,u,v,z0,beta0=map(var,("s","t","r","m","n","h","u","v","z0","beta0"))
    h2,h1=s+A[2],t+A[3]
    delta=A[5]+A[3]*s+A[2]*t
    d=[one,zero,s,t,r,delta,m,n,h,z0+h1*m+h2*n,u,v,zero]
    S=coeffs(A,d)
    E=coeffs(S,d)
    G=coeffs(E,d)
    B={i:sum((d[j]*E[20-i-j] for j in range(12-i)),zero) for i in range(3,12)}
    for i in (6,5,3): B[i]+=E[8-i]*B[8]
    weights={"m":1,"n":1}
    assert max_part(B[6],weights,2)==s*m.sq()+n.sq()
    assert max_part(B[5],weights,2)==t*m.sq()
    assert max_part(B[3]+t*B[6]+s*B[5],weights,2)==A[5]*m.sq()+A[3]*n.sq()
    assert (G[0],G[2],G[3],G[5])==(one,h2,h1,zero)
    assert max_part(E[14]+h2*E[12],weights,2)==s*m.sq()+n.sq()
    assert max_part(E[15]+h1*E[12],weights,2)==t*m.sq()
    assert max_part(E[17],weights,2)==A[5]*m.sq()+A[3]*n.sq()
    assert all(q==q.at_zero("u","v","h") for q in (E[9],E[10],E[11],E[13],E[17]))
    print("Frobenius identities: no d0^2 in the three last rows; beta top = A5*m^2+A3*n^2.")

    # The chart at pole orders (1,1,2,2,2), including unidentified lower u,v.
    wt={"m":1,"n":1,"h":2,"u":2,"v":2}
    assert max_part(S[21],wt,3)==t*m*m.sq()+s*m.sq()*n+n*n.sq()
    upper=[max_part(S[j],wt,5) for j in (22,23,25)]
    assert upper==[h.sq()*m,h.sq()*n,h.sq()*(t*m+s*n)]
    for q in (S[26]+h2*S[24],S[27]+h1*S[24],S[29]):
        max_part(q,wt,6)
    inv=coeffs([one]+[zero]*8,d)
    assert max_part(inv[8],wt,2)==h
    print("Pole (1,1,2): upper triple = h^2*(m,n,t*m+s*n); last intercept orders <=6.")

    # Tied face 2*ord_h+ord_m = 2*ord_u with p even.
    W={"m":2,"n":2,"h":3,"u":4,"v":4}
    leads=[max_part(S[j],W,8) for j in (22,23,25)]
    U,V,M,N=u,v,m,n
    assert leads==[
        h2*U.sq()+V.sq()+M.sq()*U+h.sq()*M,
        h1*U.sq()+M.sq()*V+h.sq()*N,
        h1*V.sq()+A[3]*M.sq()*U+(A[2]*M.sq()+N.sq())*V+h.sq()*(t*M+s*N)]
    lower=[max_part(q,W,10) for q in (S[26]+h2*S[24],S[27]+h1*S[24],S[29])]
    assert lower==[
        U.sq()*M+h.sq()*U,
        U.sq()*N+h.sq()*V,
        U.sq()*(t*M+s*N)+V.sq()*N+h.sq()*(A[3]*U+A[2]*V)]
    print("All six competing initial rows on the tie face checked over F2.")

    pencil=S[25]+h1*S[22]+h2*S[23]
    pencil=substitute(substitute(pencil,"u",u+h*h2),"v",v+h*h1)
    cq=coefficient(pencil,"h",2)
    assert cq+cq.at_zero("m","n")==A[3]*m+A[2]*n
    octic=E[:9][::-1]
    prefix=plus(product(octic,[zero,h1,h2,zero,one]),d[::-1])
    def low(i): return prefix[i]+octic[i]*prefix[8]
    eta=low(3)+t*low(6)+s*low(5)+E[9]
    assert cq==eta
    assert max_part(coefficient(pencil,"h",1),weights,2)==A[5]*m.sq()+A[3]*n.sq()
    assert coefficient(pencil,"h",3)==zero
    pu,pv=coefficient(pencil,"u",1),coefficient(pencil,"v",1)
    assert pu+pu.at_zero("m","n")==t*m.sq()
    assert pv+pv.at_zero("m","n")==s*m.sq()+n.sq()
    assert coefficient(pencil,"u",2)==coefficient(pencil,"v",2)==zero
    print("Combined top row cancels both squares, with the stated h^2 and affine columns.")

    # At the secondary slope p:l:H:e = 2:3:4:9 use n=x*m+d,
    # phi=t+x*(s+x²), d=1/epsilon, and v0+x*u0=V4+lower.
    x,dd,phi,U5,V4=map(var,("x","dsmall","phi","U5","V4"))
    second=substitute(substitute(S[23]+x*S[22],"u",U5+h*h2),"v",x*U5+V4+h*h1)
    second=substitute(substitute(second,"n",x*m+dd),"A3",x*A[2])
    phi_top=t+x*(s+x.sq())
    assert coefficient(second,"U5",2)==phi_top and coefficient(second,"V4",2)==x
    # Take the coefficient linear in V4 after discarding its quadratic term.
    linv=coefficient(second,"V4",1)
    assert linv+linv.at_zero("m","dsmall")==m.sq()
    hlin=coefficient(second,"h",1);hsq=coefficient(second,"h",2)
    assert hlin+hlin.at_zero("m","dsmall")==phi_top*m.sq()+x*dd.sq()
    assert hsq+hsq.at_zero("m","dsmall")==dd
    def secondary(f):
        f=substitute(f,"u",U5+h*h2)
        f=substitute(f,"v",x*U5+V4+h*h1)
        f=substitute(f,"n",x*m+dd)
        f=substitute(f,"t",x*(s+x.sq())+phi)
        return substitute(f,"A3",x*A[2])
    weights={"U5":5,"V4":4,"h":4,"m":2,"dsmall":1,"phi":-1}
    top=secondary(S[23]+x*S[22])
    bottom=secondary(S[27]+h1*S[24]+x*(S[26]+h2*S[24]))
    low_slope=secondary(E[15]+h1*E[12]+x*(E[14]+h2*E[12]))
    assert max_part(top,weights,9)==phi*U5.sq()+h.sq()*dd
    assert max_part(bottom,weights,12)==h.sq()*V4
    assert max_part(low_slope,weights,3)==m.sq()*phi
    print("Secondary 2:3:4:9 slope: combined top, bottom and d0-slope jets verified.")

def check_degree():
    # One bounded certificate for the residual rational map c(y), x=y².
    from schubert_vertical import field_mul
    def add(*ps):
        f=[0]*max(map(len,ps))
        for p in ps:
            for i,a in enumerate(p):f[i]^=a
        while f and not f[-1]: f.pop()
        return f
    def mul2(*ps):
        out=[1]
        for p in ps:
            f=[0]*(len(out)+len(p)-1)
            for i,a in enumerate(out):
                for j,b in enumerate(p): f[i+j]^=field_mul(a,b)
            out=add(f)
        return out
    def mono(k,c=1):return [0]*k+[c]
    def poly_x_in_y(p):return add(*(mono(2*i,v) for i,v in enumerate(p)))
    def isqrt(a):
        for i in range(16):
            if field_mul(i,i)==a:return i
        raise AssertionError
    def divrem(a,b):
        a=a[:]; inv=next(i for i in range(1,16) if field_mul(i,b[-1])==1)
        while len(a)>=len(b): a=add(a,mul2(b,mono(len(a)-len(b),field_mul(a[-1],inv))))
        return a
    def gcd(a,b):
        while b:a,b=b,divrem(a,b)
        return a
    A2,A3,A4,A5,A6,A7,A9,A10,A11,A13=1,2,3,5,9,7,6,4,8,10
    a,b=12,14
    S=[A3,A2]; B=[A9,0,0,0,A5]; delta=[A5,0,A3]
    U0=add([A11],mono(4,A7)); V0=add([A10^field_mul(A5,A5)],mono(4,A6^field_mul(A3,A3)))
    W0=add([A13^field_mul(A3,field_mul(A5,A5))],mono(4,A9^field_mul(A3,field_mul(A3,A3))))
    N=add(mul2(B,[b,a,1]),U0,mul2(mono(1),V0))
    # c = sqrt(N/S) + x^4 + (W0+x² U0+delta*N/S)/B.
    bY,sY,nY=map(poly_x_in_y,[B,S,N])
    sn=[isqrt(g) for g in N]; ss=[isqrt(g) for g in S]
    den=mul2(bY,sY)
    num=add(mul2(sn,ss,bY),mul2(mono(8),den),
            mul2(poly_x_in_y(add(W0,mul2(mono(2),U0))),sY),
            mul2(poly_x_in_y(delta),nY))
    assert (len(num)-1,len(den)-1,len(gcd(num,den))-1)==(18,10,0)
    print("F16 specialization: degree-18 numerator, degree-10 denominator, gcd constant.")


if __name__=="__main__":
    run()
    check_degree()
