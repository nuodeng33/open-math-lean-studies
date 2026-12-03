"""Elliptic high base and the two true low readouts on the nonzero-slope monomial chart."""
from flint import fmpq,fmpq_mpoly_ctx,fmpq_poly


def elliptic_rows(sample=None):
    R=fmpq_mpoly_ctx.get(("X","q","iq","u","s","A","B","iA","iB"))
    X,q,iq,u,s0,a0,b0,ia0,ib0=R.gens()
    one,zero=R.constant(1),R.constant(0)
    if sample is None:
        A,B,s,ia,ib=a0,b0,s0,ia0,ib0
    else:
        A,B,s=[R.constant(fmpq(v)) for v in sample]
        ia=R.constant(fmpq(1,sample[0]))
        ib=R.constant(fmpq(1,sample[1]))
    h=10*A*B
    n=5*B*(B*B-2*A**3)/2
    W0=B*(21*A**5-120*A*A*B*B)/64
    gamma=9*h*h*A*B-3*W0+3*h*n/4+9*h*h*s/8+3*n*s/2+9*h*s*s/8
    delta=4*A*B*gamma
    d=-12*h*A*B-n/2-3*h*s/4
    relation=X*X-(q*q-d)*X+delta
    def red(f):
        return (((f%relation)%(q*iq-1))%(a0*ia0-1))%(b0*ib0-1)
    def scale(k,f):
        return [red(k*x) for x in f]
    def add(*rows):
        return [sum((f[j] for f in rows if j<len(f)),zero) for j in range(max(map(len,rows)))]
    def multiply(f,g):
        out=[zero]*(len(f)+len(g)-1)
        for j,x in enumerate(f):
            for i,y in enumerate(g):
                out[i+j]+=x*y
        return list(map(red,out))
    def divide(f,g):
        assert g[-1]==one
        rem=f[:]
        quotient=[zero]*(len(f)-len(g)+1)
        for i in reversed(range(len(quotient))):
            c=rem.pop()
            quotient[i]=c
            for j,y in enumerate(g[:-1]):
                rem[i+j]=red(rem[i+j]-c*y)
        return quotient,rem
    def series(f,g,root=False):
        out=[one]
        for j in range(1,18):
            den=out if root else g
            val=(f[j] if j<len(f) else zero)-sum((den[k]*out[j-k] for k in range(1,min(len(den),j+1))),zero)
            out.append(red(val/2 if root else val))
        return out
    U=X*ib/2-3*h*A
    V=(q*q-d-X)*ia/2-3*h*B
    c2=2*(-35*A**3/16+15*A*s/4+15*B*B/8-U)/3
    c1=2*(45*A*A*B/16+15*B*s/4-V)/3
    rev=[one,zero,A,B,s,5*A*B/2,c2,c1,zero]
    target=[zero]*32+[one]
    W=series(series(target[::-1],rev),[],True)
    tau=series(W,rev)
    H=series(multiply(rev,rev),W)
    assert red(h*q*q+2*W[13])==zero and red(tau[6]-U)==red(tau[7]-V)==zero
    sigma=-(tau[9]-3*A*tau[7]/2-3*B*tau[6]/2)/2
    assert red(sigma)==q*q
    eta2=red(-W[14]-q*q*H[6]/2)
    eta1=red(-W[15]-q*q*H[7]/2)
    phi=red(W[17]+q*q*H[9]/2+3*(B*eta2+A*eta1)/2)
    constant=red(-phi*iq**2)
    y=red(iq*(eta2+constant*U/2))
    l=red(iq*(eta1+constant*V/2))
    D0=add(W[:13][::-1],scale(q,rev[::-1]),scale(q*q/2,H[:5][::-1]))
    octic,_=divide(target,multiply(D0,D0))
    M,_=divide(D0,octic)
    def low(c):
        D=add(D0,scale(u,M),[c,l,y])
        _,rem=divide(target,D)
        return [red(rem[j]-(octic[j]*rem[8] if j<len(octic) else zero)) for j in (11,10,9,7,6,5,3)]
    f=low(zero)
    slopes=[a-b for a,b in zip(low(one),f)]
    assert slopes[0]==2*h*q
    shift=red(-f[0]*iq*ia*ib/20)
    lowrows=[red(a+b*shift) for a,b in zip(f[1:],slopes[1:])]
    first,second=lowrows[:2]
    cross=red(V*first-U*second)
    pivot=cross.derivative(3)
    num=-cross.subs({3:0})
    assert first.degrees()[3]==second.degrees()[3]==2 and cross.degrees()[3]==1
    assert first.derivative(3).derivative(3)==-2*red(U)
    assert second.derivative(3).derivative(3)==-2*red(V)
    return R,d,delta,red,num,pivot,lowrows


def support(p):
    by_degree={}
    for m in p.to_dict():
        by_degree.setdefault((m[0],m[3]),[]).append(m[1]-m[2])
    return [(min(co),max(co)) for _,co in sorted(by_degree.items())]


def sample_fiber(params):
    R,d,delta,red,n,h,fs=elliptic_rows(params)
    X,q,iq,u,*_=R.gens()
    def norm(f):
        s=f.subs({0:0})
        t=f.derivative(0)
        return red(s*s+s*t*(q*q-d)+delta*t*t)
    def lift(f):
        degree=int(f.degrees()[3])
        return red(sum((R.from_dict({m[:3]+(0,)+m[4:]:v for m,v in f.to_dict().items() if m[3]==j})*
                        red(n**j)*red(h**(degree-j)) for j in range(degree+1)),R.constant(0)))
    def uni(f):
        co={m[1]-m[2]:v for m,v in f.to_dict().items()}
        return fmpq_poly([co.get(j,0) for j in range(min(co),max(co)+1)])
    F,G=map(lift,fs[:2])
    A,B=params[:2]
    gap=X/(2*B)-30*A*A*B
    companion=gap.subs({0:0})+gap.derivative(0)*(q*q-d-X)
    normgap=red(gap*companion)
    assert normgap.derivative(1).derivative(1)==R.constant(-30*A*A)
    scaled=red(q**16*F*companion)
    P,rem=divmod(scaled,normgap)
    assert not rem and P.degrees()[2]==0
    assert P.subs({0:0}).degrees()[1]==36 and P.derivative(0).degrees()[1]==34
    # Only the two-dimensional algebra at each q is used in this readout.
    # The target is the polynomial obtained independently by exact division above.
    data=[]
    for value in range(1,40):
        nu=normgap.subs({1:value})
        if not nu:
            continue
        at=scaled.subs({1:value})/nu.leading_coefficient()
        data.append((value,at.subs({0:0}).leading_coefficient(),at.derivative(0).leading_coefficient()))
        if len(data)==37:
            break
    assert len(data)==37
    constant=P.subs({0:0})
    assert all(y==constant.subs({1:x}).leading_coefficient() for x,y,_ in data)
    assert all(y==P.derivative(0).subs({1:x}).leading_coefficient() for x,_,y in data)
    N=uni(norm(F))
    assert N.degree()==74 and N.gcd(N.derivative()).degree()==0
    assert N.gcd(uni(norm(h))).degree()==0
    cross=red(F.subs({0:0})*G.derivative(0)-G.subs({0:0})*F.derivative(0))
    H=N.gcd(uni(cross))
    assert uni(norm(P)).gcd(H).degree()==72 and norm(P).degrees()[1]==72
    fac=H.factor()[1]
    assert len(fac)==1 and fac[0][0].degree()==72 and fac[0][1]==1
    assert N.gcd(uni(F.derivative(0))).degree()==0
    for f in fs[2:]:
        v=lift(f)
        needed=red(F.subs({0:0})*v.derivative(0)-v.subs({0:0})*F.derivative(0))
        assert uni(needed).gcd(H).degree()==0
    return N,H


def main():
    R,d,delta,red,n,h,fs=elliptic_rows()
    X,q,iq,u,s,A,B,*_=R.gens()
    assert d*d-4*delta!=0 and delta!=0
    for f,budget in zip(fs[:2],(0,2)):
        assert support(f)==[(-10,8),(-3,4),(0,budget),(-10,6),(-3,2),(0,0)]
    assert support(h)==[(-1,6),(-1,4)] and support(n)==[(-8,10),(-8,8)]
    N,H=sample_fiber((1,1,0))
    assert (N//H).gcd(fmpq_poly([-99,0,320])).degree()==2
    _,other=sample_fiber((1,1,1))
    from flint import nmod_poly
    def cycles(poly,p):
        m=nmod_poly([int(x.numerator)*pow(int(x.denominator),-1,p) for x in poly.coeffs()],p)
        assert m.degree()==72 and m.gcd(m.derivative()).degree()==0
        return sorted(f.degree() for f,e in m.factor()[1])
    assert cycles(H,17)==[3,5,27,37] and cycles(H,137)==[1,1,2,15,53]
    assert cycles(H,29)==[6,24,42] and cycles(other,29)==[1,2,3,5,9,52]
    print("The true two-row horizontal degree on the marked elliptic family is 72 with geometric monodromy S72.")


if __name__=="__main__":
    main()
