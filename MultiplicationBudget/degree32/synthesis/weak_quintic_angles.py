"""Finite weak-quintic heads with the full linear octic angle."""
from flint import fmpq_mpoly_ctx, nmod_poly, fmpq


def equations():
    ctx=fmpq_mpoly_ctx.get(("w","i","t","r","z"))
    w,inv,t,r,z=ctx.gens()
    one,zero=ctx.constant(1),ctx.constant(0)
    def norm(a):
        return a % (w*inv-1)
    def add(*p):
        return [sum((f[j] for f in p if j<len(f)),zero) for j in range(max(map(len,p)))]
    def mul(a,b,n):
        return [norm(sum((c*b[k-j] for j,c in enumerate(a) if 0<=k-j<len(b)
                         and not (j%2 and (k-j)%2)),zero)) for k in range(n+1)]
    def scale(s,f):
        return [norm(s*a) for a in f]
    def series(a,b,n,square=False):
        p=[one]
        for k in range(1,n+1):
            f=(a[k] if k<len(a) else zero)
            terms=p if square else b
            for j in range(1,min(k+1,len(terms))):
                if not (j%2 and (k-j)%2):
                    f-=terms[j]*p[k-j]
            p.append(norm(f/2 if square else f))
        return p
    def rem(f,d):
        f=f[:]
        for k in reversed(range(len(f)-len(d)+1)):
            h=f[k+len(d)-1]
            for j in range(len(d)):
                if not(k%2 and j%2):
                    f[k+j]=norm(f[k+j]-h*d[j])
        return f[:len(d)-1]
    b=1+z/4
    d=(441-1280*w*w)/280-9*z/160
    C=[one,zero,one,b,zero,(5*b-z)/2,zero,d,t]
    Y=[one,zero,zero,z]+[zero]*29
    W=series(series(Y,C,17),[],17,True)
    H=series(mul(C,C,17),W,17)
    J=series(C,W,17)
    assert W[13]==-5*w*w
    a=-W[14]-w*w*H[6]/2
    b1=-W[15]-w*w*H[7]/2
    phi=W[17]+w*w*H[9]/2+a*J[3]+b1*J[2]
    assert phi.degrees()[-1]==1
    f0=phi.subs({4:0});f1=phi.derivative(4)
    c=C[::-1];m=add(W[:13][::-1],scale(w*w/2,H[:5][::-1]),[r*w])
    u=add(scale(w,c),scale(r,[zero,(z-3*b)/2,-3*one/2,zero,one]),[zero,b1*inv,a*inv])
    D=add(m,u)
    n=add(Y[::-1],mul(c,add(scale(-1,mul(m,m,24)),mul(u,u,24)),32))
    g=rem(mul(c,u,16),D)
    assert g[11]==10*w
    n=rem(n,D)
    n=add(n,scale(-n[11]*inv/10,g))
    n=add(n,scale(-n[8],c))
    out=[]
    for j in [9,7,6,5,3]:
        f=norm(n[j]*w**8); assert f.degrees()[1]==0
        dz=f.degrees()[4]
        h=sum((ctx.from_dict({(a,0,b,c,0):coef})*(-f0)**e*f1**(dz-e)
               for (a,i,b,c,e),coef in f.to_dict().items()),zero)
        assert not h % w**4
        h=h//w**4
        assert h % w
        while not h%f1:h=h//f1
        out.append(h)
    return out,f0,f1


def exceptional_zero_corner():
    from sextic_resonance import one, zero, series, multiply, quotient, remainder, q
    E=5833*one/61
    b=1+E/4
    d=-7425*one/1952
    Y=[one,zero,zero,E]+[zero]*29
    C=[one,zero,one,b,zero,(5*b-E)/2,zero,d,zero]
    def square_root(c):
        return series(series(Y,c,17),[],17,sqrt=True)
    actual=C[:]
    actual[-1]=429*one/2240
    value=square_root(actual)
    assert value[14]==0 and -value[15]==281325*one/1748992
    W=square_root(C)
    D=W[:13][::-1]
    V=quotient(Y[::-1],multiply(D,D,24))
    J=quotient(remainder(Y[::-1],multiply(D,D,24)),D)
    M,L=quotient(D,V),remainder(D,V)
    def coeff(f,j):
        return f[j] if j<len(f) else zero
    p=(J[6]+2*q*L[6])/b
    low=[]
    for i in (7,5,3):
        low.append(-coeff(J,i-1)-2*q*coeff(L,i-1)-3*q*q*coeff(M,i-1)
                   +p*(coeff(V,i-2)-V[6]*V[i]))
    assert low[0]==0
    assert low[1]*99565568==-298696704*q*q+128369920*q+20113665
    assert low[2]*199131136==896090112*q*q+736624896*q+56808037
    assert low[1].numer.gcd(low[2].numer).degree()==0
    print("The remaining rational leading angle has no common seventh, fifth and third slot.")

def main():
    exceptional_zero_corner()
    rows, phi0, phi1=equations()
    ctx=fmpq_mpoly_ctx.get(("w","t","r"))
    w,t,r=ctx.gens()
    def lift(p):
        return ctx.from_dict({(a,b,c):v for (a,i,b,c,z),v in p.to_dict().items()})
    ps=list(map(lift,rows)); guard=lift(phi1)
    quartic=1228800*w**4-1659200*w*w+17241
    pivot=lift(phi0).resultant(guard,1)
    assert not pivot%quartic and not quartic%pivot
    assert [(f.degree(),e) for f,e in nmod_poly([17241,0,-1659200,0,1228800],43).factor()[1]]==[(4,1)]
    plane=[]
    for p in ps[1:]:
        h=ps[0].resultant(p,2)
        common=w**8*guard**2
        assert not h%common
        plane.append(h//common)
    gcd=None
    for p,degree in zip(plane[1:],(741,839,857)):
        h=plane[0].resultant(p,1)
        assert h.degrees()==(degree,0,0)
        gcd=h if gcd is None else gcd.gcd(h)
    expected=w**38*(320*w*w-63)**18*quartic**36
    assert not expected%gcd and not gcd%expected

    # After putting r=v/w^2 the two leading constant coefficients give the w=0 guards.
    corners=[]
    for f in ps[:2]:
        terms=f.to_dict()
        order=min(a-2*j for a,b,j in terms)
        assert order==0
        corners.append(ctx.from_dict({(0,b,0):c for (a,b,j),c in terms.items() if a==0 and j==0}))
    g=corners[0].gcd(corners[1])
    tquad=368640*t*t-162304*t+18711
    expected=(2240*t-429)*tquad
    assert not g%expected and not expected%g
    assert 162304**2-4*368640*18711<0
    val=fmpq(429,2240)
    e=-lift(phi0).subs({0:0,1:val})/guard.subs({0:0,1:val})
    assert e==ctx.constant(fmpq(5833,61))
    print("Exact Q eliminants have degrees 741, 839 and 857; their nonzero common angles all have even degree.")
    print("At the vanishing half-difference only t=429/2240 can have odd residue degree.")


if __name__=="__main__":
    main()
