"""Exact four-block long division and saturated residue charts over Q."""
import sympy as S


def rows(generic):
    U, V, T, K, L, A, B, r, p = S.symbols("U V T K L A B r p")
    if not generic:
        A = B = 0
        r = p = S.Integer(1)
    k, l = (K+A)/2, (L+B)/2
    d, f = A+k, B+l
    chi = A*l+B*k-2*k*l-2*r*p/3
    # T=t/q^2. Losses 1 are absent. Loss 4 cannot feed 2,3 or 5.
    divisor = {
        0: {12:1, 8:1, 4:U+S.Rational(1,2), 0:V+3*U},
        2: {10:d, 6:A+r/3, 2:(A-k)/2+U*k+r*(1+3*T)/6},
        3: {9:f, 5:B+p/3, 1:(B-l)/2+U*l+p*(1+3*T)/6},
        5: {7:chi+A*l+B*k, 3:chi+(l*r+k*p)/3}}
    p27 = 2*(chi+A*l+B*k)+2*d*f+2*A*f+2*B*d+chi
    target = {0:{32:1}, 2:{30:3*A+2*k}, 3:{29:3*B+2*l}, 5:{27:p27}}
    quotient, remainder = {}, {}
    for loss in (0,2,3,5):
        row = [target[loss].get(i,0) for i in range(33)]
        for m in (2,3,5):
            if loss-m in quotient:
                for i,c in enumerate(quotient[loss-m]):
                    for j,a in divisor[m].items():
                        row[i+j] -= a*c
        qrow = [0]*21
        for i in range(20,-1,-1):
            qrow[i] = S.expand(row[i+12])
            for j,a in divisor[0].items():
                row[i+j] -= qrow[i]*a
        quotient[loss], remainder[loss] = qrow, list(map(S.expand,row[:12]))
    z = remainder
    f6, f5 = z[2][6]-A*z[0][8], z[3][5]-B*z[0][8]
    f3 = z[5][3]-chi*z[0][8]
    fs = (z[5][11], z[3][9], f6, f5, f3-(A*f5+B*f6)/2,
          z[5][7]-A*z[3][9]-B*z[2][10], z[2][10])
    return list(map(S.expand, fs))


def support_bounds():
    """Track (power of q, exponent of r minus exponent of p), with U,V,T formal."""
    one = {(0,0)}
    empty = set()
    def mul(*sets):
        result = one
        for items in sets:
            result = {(i+a,j+b) for i,j in result for a,b in items}
        return result
    def shift(z,n):
        return {(i+n,j) for i,j in z}
    def get(lst,i):
        return lst[i] if 0 <= i < len(lst) else empty
    def quotient(f,g,n,square=False):
        out=[one]
        for i in range(1,n+1):
            value=set(get(f,i))
            den=out if square else g
            for j in range(1,i+1):
                value |= mul(get(den,j),out[i-j])
            out.append(value)
        return out
    def product(f,g):
        return [set.union(empty,*(mul(get(f,j),get(g,i-j)) for j in range(i+1)))
                for i in range(len(f)+len(g)-1)]
    Y=[one,empty]+[one]*31
    C=[one,empty,one,one,{(1,0)},one,{(0,0),(1,0),(1,1)},{(0,0),(1,0),(1,-1)},empty]
    W=quotient(quotient(Y,C,15),[],15,True)
    H=quotient(product(C,C),W,7)
    D=[W[i] | shift(get(C,i-4),1) | shift(get(H,i-8),2) for i in range(13)]
    # H plus part only enters the star divisor through deficit 12.
    for loss in (10,11):
        D[loss] |= shift(W[loss+4],-1) | shift(H[loss-4],1) | {(2,1 if loss==10 else -1)}
    for loss in (8,10,11):D[loss] |= {(2,0)}
    D[12] |= {(2,0),(3,0)}
    # Divide monically, then project off the octic.
    row=[set(item) for item in reversed(Y)]
    for i in range(20,-1,-1):
        for loss in range(1,13):
            row[i+12-loss] |= mul(row[i+12],D[loss])
    for i in (6,5,3):row[i] |=row[8]
    row[3] |= row[6] | row[5]
    row[7] |= row[9] | row[10]
    for i,power in ((11,4),(10,5),(9,5),(7,5),(6,6),(5,6),(3,6)):
        assert max(x for x,y in row[i])<=power
        normal_charge = {6:1,10:1,5:-1,9:-1}.get(i,0)
        for q_exp,charge in row[i]:
            drop = power-q_exp
            assert abs(charge-normal_charge) <= (1 if drop==0 else 3*drop)

def main():
    support_bounds()
    U,V,T,K,L,r,p = S.symbols("U V T K L r p")
    fs = rows(False)
    weights = (r*p,p,r,p,r*p,r*p,r)
    for raw, angle, weight in zip(rows(True), fs, weights):
        assert S.cancel(raw-weight*angle.subs({K:K/r,L:L/p})) == 0
    # In the equal-head chart the unknown tenth row is a multiple of row 9.
    assert S.expand((fs[6]-fs[1]).subs(L,K)) == 0
    quotient = S.cancel((fs[2]-fs[3])/(K-L))
    charts = (
        ("zero theta, unequal normalized heads", [a.subs(T,0) for a in fs[:5]]+[quotient], (U,V,K,L)),
        ("zero theta, equal normalized heads", [a.subs({T:0,L:K}) for a in fs[:6]], (U,V,K)),
        ("opposite normalized heads", [a.subs(L,-K) for a in fs[:5]], (U,V,K,T)))
    for name, eq, variables in charts:
        basis = S.groebner(eq,*variables,order="grevlex",domain=S.QQ)
        assert [a.as_expr() for a in basis.polys] == [1]
        print(name, ": [1]")
    # Extract the primitive two-variable equations for either unequal-rate limit.
    F = 24*U**3-42*U-24*V+6
    G = 84*U**2+48*U*V-44*U-8*V+1
    H5 = 12*U**2+36*U+20*V-3
    H6 = 60*U+24*V-6
    assert S.expand(-24*fs[2].subs(T,0)-K*F-G) == 0
    assert S.expand(12*fs[1].subs(T,0)-L*H6+H5) == 0
    for h in (H5,H6):
        assert S.groebner([F,G,h],U,V,domain=S.QQ).polys[0].as_expr()==1
    print("Generic two-colour identities and two limiting ideals verified.")


if __name__ == "__main__":
    main()
