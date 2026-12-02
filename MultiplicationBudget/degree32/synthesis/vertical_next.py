"""Universal identities for the finite-unit exceptional divisor, over F_2.

Uses the original synthesis sparse polynomial ring. No point count is inferred
from a finite-field evaluation. Coefficient names Ai are target deficits.
"""
from schubert_direction import Poly, var, zero, one


def product(a, b):
    out = [zero] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def plus(a, b):
    return [(a[i] if i < len(a) else zero) + (b[i] if i < len(b) else zero)
            for i in range(max(len(a), len(b)))]


def substitute(poly, name, value):
    answer = zero
    for term in poly:
        part = one
        for label in term:
            part *= value if label == name else var(label)
        answer += part
    return answer


def coefficient(poly, name, degree):
    return Poly(tuple(i for i in term if i != name)
                for term in poly if term.count(name) == degree)


def divide(dividend, divisor):
    rem = list(dividend)
    quotient = [zero] * (len(rem) - len(divisor) + 1)
    for i in reversed(range(len(quotient))):
        quotient[i] = rem[i+len(divisor)-1]
        for j, a in enumerate(divisor):
            rem[i+j] += quotient[i] * a
    return quotient, rem[:len(divisor)-1]


def quartic_pole():
    """Variation with respect to the high coordinate d4, off the centre as well."""
    s,t,r,m,n,h,z = map(var, ("s","t","r","m","n","h","z"))
    c = [var(f"c{i}") for i in range(9)]
    c[8],c[7] = one,zero
    a, b, c3 = c[6],c[5],c[3]
    h2,h1 = s+a,t+b
    cap = [zero,h1,h2,zero,one]
    d7 = c3+b*s+a*t
    d = [zero,zero,zero,z,h,n,m,d7,r,t,s,zero,one]
    j, rem = divide(product(c,c),d)
    assert rem[11] == d7
    def pi(poly,i):
        return poly[i]+c[i]*poly[8]
    y4j=[zero]*4+j
    assert (pi(y4j,6),pi(y4j,5),pi(y4j,3)) == (h2,h1,c3)
    assert c3+t*h2+s*h1 == d7
    cap2=product(cap,cap)
    j2,_=divide(product(cap2,c),d)
    assert j2[1:] == cap[1:]
    cubic=product(cap,j2)
    assert [pi(cubic,i) for i in (6,5,3)] == [a,b,c3]


def main():
    quartic_pole()
    p = [one, zero] + [var(f"A{i}") for i in range(2,18)]
    s, r, h, w = map(var, ["s", "r", "h", "w"])
    t = p[3]
    delta = p[5] + p[3]*s + p[2]*t
    d = [one, zero, s, t, r, delta, zero, zero, h, zero, zero, zero, zero]
    e = []
    def next_coeff():
        j = len(e)
        e.append(p[j]+sum((d[i].sq()*e[j-2*i] for i in range(1,j//2+1)),zero))
    while len(e) < 9:
        next_coeff()
    c = e[:9][::-1]
    assert (c[6],c[5],c[3]) == (p[2],p[3],p[5])
    H = [zero,zero,s+p[2],zero,one]
    ch = product(c,H)
    g8 = ch[8] + r
    d[6],d[7] = [ch[i]+g8*c[i] for i in (6,5)]
    while len(e) < 18:
        next_coeff()
    b = {20-j:sum((d[i]*e[j-i] for i in range(j-8)), zero)
         for j in range(9,18)}
    b11 = b[11]
    j,mstar=divide(product(c,c),d[::-1])
    ell=lambda f:f[7] + p[3]*f[10] + p[2]*f[9]
    assert mstar[11] == delta
    znum = b11*ell(mstar) + delta*ell(b)
    F = b11*(ch[3]+g8*c[3]+b11)+znum
    assert coefficient(F,"r",2) == delta.sq()
    assert coefficient(F,"r",1) == b11*delta
    assert not any("h" in term or term.count("r")>2 for term in F)
    assert substitute(F+b11.sq(),"A5",t*(s+p[2])) == zero
    assert coefficient(F,"A13",1) == delta
    assert not any("A15" in term or "A17" in term for term in F)
    # K=G+aJH gives the same two free transverse row coordinates.
    jh=product(j,H)
    assert jh[6]+jh[8]*c[6]==jh[5]+jh[8]*c[5]==zero
    assert jh[3]+jh[8]*c[3] == delta

    # L's high rows before projection depend only on B3,...,B11, hence
    # are independent of z=d3. The D term uses D7 and higher or D4 in L5.
    dlow = d[::-1]
    def L(i):
        return (b[i-2]+w*b[i-1]+b11*dlow[i-1]+(b[10]+w*b11)*dlow[i])
    def bp(i):
        return b[i]+c[i]*b[8] if i in (6,5,3) else b[i]
    def lp(i):
        return L(i)+c[i]*L(8) if i in (6,5) else L(i)
    # Kill b, then X=rho(y^2 C) and V=rho(y C). Multiplying by b11
    # avoids inverses. The high pivots of X,V are (1,0),(0,1).
    def X(i):
        return c[i-2]+(c[6]*c[i] if i in (6,5) else zero)
    def V(i):
        return c[i-1]+(c[7]*c[i] if i in (6,5) else zero)
    L11 = L(11)
    rr={i:b11*lp(i)+L11*bp(i) for i in (10,9,7,6,5)}
    test1=rr[7]+p[3]*rr[10]+p[2]*rr[9]
    test2=rr[5]+w*rr[6]+(X(5)+w*X(6))*rr[10]+(V(5)+w*V(6))*rr[9]
    for f,a,slope in ((test1,"A15",b11),(test2,"A17",b11)):
        assert f+f.at_zero(a)==var(a)*slope
        assert f==f.at_zero("h")
    assert test1 == test1.at_zero("A17")

    # d4 variation of B and L on the centre, with s=A2+w^2.
    j1=[b[8]+s*b[10]+t*b11,b[9]+s*b11,b[10],b11]
    j2=[var("j0"),zero,s+p[2],zero,one]
    g=[zero,w,one]
    l1=plus(product(g,j1),[zero]*4+[b[10]+w*b11,b11])
    l2=product(g,j2)
    assert l1[5]==zero and l1[3]==L11
    assert (l2[6],l2[5])==(one,w)
    assert l2[3]+t+s*w==t+p[2]*w
    print("Centre: F2=delta^2, F1=b11*delta; F|delta=0=b11^2.")
    print("Plane rank: the two separating functions have independent A15,A17 slopes b11.")
    print("Last output has h coefficient 1 after normalization, quadratic coefficient lambda*(A3+A2*w).")
    print("d4 variation: the reconstructed divisor shifts by hH; cubic intercept rows (6,5,3)=(A2,A3,A5).")


if __name__ == "__main__":
    main()
