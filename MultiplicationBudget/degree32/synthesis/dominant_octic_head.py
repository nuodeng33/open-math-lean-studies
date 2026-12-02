"""Univariate resultant obstruction when the sextic slot of the octic dominates.

Calculations are over Q(q). In an odd slot retain the first odd coefficient,
in an even slot retain the constant coefficient. Thus two odd contributions
multiply to zero; the formal odd tag is the cubic power of the input scale.
"""
from flint import fmpq_mpoly_ctx
from sympy import QQ
from sympy.polys import field


F,q=field("q",QQ)
one,zero=F.one,F.zero


def at(p,i):
    return p[i] if 0<=i<len(p) else zero


def add(*ps):
    return [sum((at(p,i) for p in ps),zero) for i in range(max(map(len,ps)))]


def scale(a,p):
    return [a*c for c in p]


def pair(a,b,i,j):
    return zero if i%2 and j%2 else a*b


def multiply(a,b,n):
    return [sum((pair(a[i],at(b,k-i),i,k-i) for i in range(min(k+1,len(a)))),zero)
            for k in range(n+1)]


def series(a,b,n,sqrt=False):
    out=[one]
    for k in range(1,n+1):
        if sqrt:
            correction=sum((pair(out[i],out[k-i],i,k-i) for i in range(1,k)),zero)
            out.append((at(a,k)-correction)/2)
        else:
            correction=sum((pair(b[i],out[k-i],i,k-i)
                            for i in range(1,min(k+1,len(b)))),zero)
            out.append(at(a,k)-correction)
    return out


def remainder(p,d):
    p=p[:]
    assert d[-1]==1 and (len(d)-1)%2==0
    for i in range(len(p)-len(d),-1,-1):
        high=p[i+len(d)-1]
        for j,c in enumerate(d):
            p[i+j]-=pair(high,c,i,j)
    return p[:len(d)-1]


def inverse():
    b=(320*q**2-126)/(1280*q**2-441)
    chi,k,l=(5*b-1)/2,-3*one/2,(1-3*b)/2
    h=chi-l-b*k+2*k*l
    constant=(409600*q**4+619200*q**2-35343)/(2560*(320*q**2-63))
    c_rev=[one,zero,one,b,zero,chi,zero,zero,constant]
    target_rev=[one,zero,zero,one]+[zero]*29
    W=series(series(target_rev,c_rev,17),[],17,sqrt=True)
    H=series(multiply(c_rev,c_rev,17),W,17)
    J=series(c_rev,W,17)
    assert -2*W[13]/h==q*q
    eta2=-W[14]-q*q*H[6]/2
    eta1=-W[15]-q*q*H[7]/2
    assert W[17]+q*q*H[9]/2+eta2*J[3]+eta1*J[2]==0
    mean=add(W[:13][::-1],scale(q*q/2,H[:5][::-1]))
    c,L,Y=c_rev[::-1],[zero,l,k,zero,one],target_rev[::-1]
    def low(r):
        m=add(mean,[r])
        u=add(scale(q,c),scale(r/q,L),scale(1/q,[zero,eta1,eta2]))
        d=add(m,u)
        n=add(Y,multiply(c,add(scale(-1,multiply(m,m,24)),multiply(u,u,24)),32))
        g=remainder(multiply(c,u,16),d)
        assert g[11]==q*h
        n=remainder(n,d)
        n=add(n,scale(-n[11]/g[11],g))
        n=add(n,scale(-n[8],c))
        return [n[i] for i in (9,7,6,5,3)]
    return low


def main():
    low=inverse()
    samples=[low(i*one) for i in (0,1,-1,2,3)]
    ctx=fmpq_mpoly_ctx.get(("w","r"))
    w,r=ctx.gens()
    def lift(p):
        return sum((int(c.numerator)*w**i[0]/int(c.denominator) for i,c in p.items()),ctx.constant(0))
    rows=[]
    guards=w*(320*w*w-63)*(1280*w*w-441)
    for a,b,c,d,check in zip(*samples):
        quadratic=(b+c)/2-a
        cubic=(d-4*quadratic-b+c-a)/6
        coeffs=[a,b-a-quadratic-cubic,quadratic,cubic]
        assert sum(v*3**i for i,v in enumerate(coeffs))==check
        den=F.ring.one
        for v in coeffs:
            den=den.lcm(v.denom)
        assert not (guards**12)%lift(den)
        rows.append(sum((lift(v.numer*den.exquo(v.denom))*r**i
                         for i,v in enumerate(coeffs)),ctx.constant(0)))
    assert [tuple(map(int,p.degrees())) for p in rows]==[(12,2),(15,2),(16,3),(17,3),(18,3)]
    gcd=rows[0].resultant(rows[1],1)
    for p in rows[2:]:
        gcd=gcd.gcd(rows[0].resultant(p,1))
    expected=w*w*(320*w*w-63)**4
    assert not gcd%expected and not expected%gcd
    # In the exceptional q/A² -> 0 chart, set r = v/q in the scaled
    # equations. Clearing q^4 is regular in the original monic equations,
    # as shown via the independent polynomial-shift formula in the report.
    corner=[]
    for p in rows[:2]:
        terms=p.to_dict()
        order=min(i-j for i,j in terms)
        assert order==0
        f=sum((a*r**j for (i,j),a in terms.items() if i-j==0),ctx.constant(0))
        corner.append(f)
    assert corner[0].degrees()[1]==corner[1].degrees()[1]==2
    assert corner[0].resultant(corner[1],1).degrees()==(0,0)
    print("Five native reduced rows, bidegrees (12,2),(15,2),(16,3),(17,3),(18,3).")
    print("Common resultant gcd is a scalar times q^2*(320*q^2-63)^4.")
    print("At q=0, the rescaled ninth and seventh quadratics have nonzero constant resultant.")


if __name__=="__main__":
    main()
