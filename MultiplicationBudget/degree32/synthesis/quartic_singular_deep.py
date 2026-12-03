"""Newton and centre equations for the weak half-difference on h=0 at a generic head."""
from flint import fmpq_mpoly_ctx
from quartic_zero_quintic import native_support, prove_weight, model


def support():
    _,rows=native_support()
    support=[{tuple(map(int,m[:5]))+(0,) for m in f.to_dict()} for f in rows]
    H,P,R,G,J=[tuple(int(i==j) for i in range(6)) for j in range(5)]
    def add(*vs):return tuple(map(sum,zip(*vs)))
    def sub(a,b):return tuple(x-y for x,y in zip(a,b))
    def gt(a,b):return (sub(a,b),True)
    def ge(a,b):return (sub(a,b),False)
    def prove(n,b,allowed,co):
        for m in support[n]-set(allowed):prove_weight(tuple(co),sub(m,b))
    base=[gt(H,P),(P,True),(R,True)]
    p2=add(P,P);p3=add(P,p2);r2=add(R,R);r3=add(R,r2)
    pr=add(P,R);hr=add(H,R);prr=add(P,r2)
    # Given g,j=O(p²+pr²) and r² >> p, row 6 has just its r³ head.
    prove(0,r3,[r3],base+[gt(P,r2),ge(G,prr),ge(J,prr)])
    # At equality only r³ and pr survive.
    prove(0,r3,[r3,pr],base+[ge(P,r2),ge(r2,P),ge(G,p2),ge(J,p2)])
    base+=[gt(r2,P),ge(G,p2),ge(J,p2)]
    # The bounded-T theorem can have D8 bounded: theta=O(p) rather
    # than o(p). Every other coefficient is still integral. At r>>p
    # we need only strict separation from max(r^3,theta*r).
    common=[ge(H,P),(P,True),(R,True),ge(r2,P),ge(G,p2),ge(J,p2)]
    for lower,other in ((r3,hr),(hr,r3)):
        for row in (0,1,3):
            prove(row,lower,[r3,hr,pr],common+[gt(P,R),ge(other,lower)])
    for row in (0,1,3):
        prove(row,hr,[r3,hr,pr],common+[ge(R,P),gt(p3,hr)])
    # Separate precisely r³,pr,theta*r before applying the two head identities.
    special=[r3,pr,hr]
    for b,other in ((hr,p3),(p3,hr)):
        for n in (0,1,3):
            for m in support[n]-set(special):
                # Every such monomial is at most order max(p³,theta*r)
                # (non-strict on p³, strict when theta*r dominates p³).
                if m in (p3,add(P,G),add(P,J)):continue
                prove_weight(tuple(base+[ge(other,b)]),sub(m,b))
    # To compute the final constants when r=O(p) and theta*r=O(p³).
    co=base+[ge(R,P),ge(hr,p3)]
    for n in (0,1,3):
        prove(n,p3,special+[p3,add(P,G),add(P,J)],co)
    for n in (2,4):prove(n,p2,[p2,G,J],co)


def high():
    C=fmpq_mpoly_ctx.get(('s','A','B','Y30','Y29','Y28','Y27','Y26','Y25','Y24','Y23','K','L'))
    s,A,B,S,T,H4,H,Y26,Y25,Y24,Y23,K,L=C.gens();one=C.constant(1);zero=C.constant(0)
    k=(S-3*A)/2;l=(T-3*B)/2;d10=A+k;d9=B+l
    chi=(H-4*A*d9-4*B*d10+4*A*B-2*d10*d9)/3;h=chi-A*l-B*k+2*k*l
    dy=[one,zero,S,T,H4,H,Y26,Y25,Y24,Y23]
    def raw(c2,c1):
        c=[one,zero,A,B,s,chi,c2,c1,zero,zero]
        q,w,tau=[],[],[]
        for i in range(10):
            q.append(dy[i]-sum((c[j]*q[i-j] for j in range(1,i+1)),zero))
            w.append((q[i]-sum((w[j]*w[i-j] for j in range(1,i)),zero))/2 if i else one)
            tau.append(w[i]-sum((c[j]*tau[i-j] for j in range(1,i+1)),zero))
        return w,tau
    w,t=raw(zero,zero);w,tt=raw(2*(t[6]-K)/3,2*(t[7]-L)/3)
    n=tt[9]+(A-k)*tt[7]+(B-l)*tt[6]-3*h*s/2
    assert not n.derivative(0)
    assert not (w[6]-A*w[4]).derivative(0) and not (w[7]-B*w[4]).derivative(0)
    assert (w[9]-chi*w[4]).derivative(0)==h/2
    src,rows=native_support()
    args=([zero]*5+[B,A,S,T,H,zero,zero,zero,H4,Y26,Y25,Y24,Y23]+[zero]*20)[:len(src.gens())]
    def col(i,m):
        return src.from_dict({(0,)*5+e[5:]:v for e,v in rows[i].to_dict().items() if e[:5]==m})
    mids=list(args)
    mids[10:13]=[A,B,chi]
    for j in (2,4):
        quadratic=col(j,(0,1,2,0,0))
        assert not quadratic.compose(*mids,ctx=C)
        assert all(sum(m[10:13])<=1 for m in quadratic.to_dict())
    # In the chart inverse(s)=x and d=s^6/D0, all d exponents are
    # nonnegative integers. The only seemingly negative x powers are
    # combined by the following three z*r identities and the J11 identity.
    for i,dx,dd in ((0,3,3),(1,3,3),(2,2,2),(3,3,3),(4,2,2),(5,3,1)):
        bad=set()
        for mon in rows[i].to_dict():
            ht,p,r,y,z=map(int,mon[:5])
            degree_d=ht+p+2*(r+y+z)-dd
            assert degree_d>=0 and degree_d%3==0
            if 2*ht+p+r+2*y+2*z-dx<0:bad.add((ht,p,r,y,z))
        assert bad==({(0,1,1,0,0)} if i in (0,1,3) else {(0,1,0,0,0),(1,0,0,0,0)} if i==5 else set())
    eleven=col(5,(0,1,0,0,0));C0=eleven.subs({10:0,11:0,12:0}).compose(*args,ctx=C)
    coeffs=[eleven.derivative(j).compose(*args,ctx=C) for j in (10,11,12)]
    assert col(5,(1,0,0,0,0)).compose(*args,ctx=C)+C0*w[4]+sum((z*v for z,v in zip(coeffs,(w[6],w[7],w[9]))),zero)==0
    assert C0+sum((z*v for z,v in zip(coeffs,(A,B,chi))),zero)==2*h
    tr=[];cube=[];half=[]
    for i in (0,1,3):
        a=col(i,(0,1,1,0,0));free=a.subs({10:0,11:0,12:0}).compose(*args,ctx=C)
        coeffs=[a.derivative(j).compose(*args,ctx=C) for j in (10,11,12)]
        tr.append(col(i,(1,0,1,0,0)).compose(*args,ctx=C)+free*w[4]+sum((x*z for x,z in zip(coeffs,(w[6],w[7],w[9]))),zero))
        cube.append(col(i,(0,0,3,0,0)).compose(*args,ctx=C))
        half.append(free+sum((x*z for x,z in zip(coeffs,(A,B,chi))),zero))
    assert half==[zero,zero,2*h] and cube[2]-k*cube[1]-l*cube[0]==h
    assert tr[0]==-2*K and tr[1]==-2*L
    assert tr[2]-k*tr[1]-l*tr[0]==-2*n-3*h*s

    # A different chart, T6=a/x and q/s a finite cubic angle. Only the
    # coefficient of D4 in the constant-free eleventh remainder can exceed
    # x^-8. Its terms of degree two in (s,q) are multiples of h.
    def weighted_head(f,q,N):
        out=zero
        D=[w[4]+q,w[6]+A*q,w[7]+B*q,w[9]+chi*q]
        for ix,val in f.to_dict().items():
            e=list(ix);d=e[10:13]
            e[10:13]=[0,0,0]
            out+=src.from_dict({tuple(e):val}).compose(*args,ctx=C)*D[0]**(N-sum(d))*D[1]**d[0]*D[2]**d[1]*D[3]**d[2]
        return out
    def ce(q):
        return sum((weighted_head(col(5,(2-j,j,1,0,0)),q,j) for j in range(3)),zero)
    a0=ce(zero);a1=(ce(one)-ce(-one))/2;a2=(ce(one)+ce(-one))/2-a0
    assert a0.derivative(0).derivative(0)==3*h/2 and a2==-3*h
    for z in (0,11,12):assert not a1.derivative(z)
    assert not a0.derivative(0).derivative(11) and not a0.derivative(0).derivative(12)
    assert a0.degrees()[11:13]==(1,1)


def low():
    _,raw=model()
    C=fmpq_mpoly_ctx.get(('p','r','g','j','P','Q','a','b'))
    p,r,g,j,P,Q,a,b=C.gens();zero=C.constant(0)
    A=2*P+a;B=2*Q+b;k=P-3*a/2;l=Q-3*b/2;Y27=56*P*Q-30*a*b
    chi=-15*a*b/2+P*B+Q*A-2*P*Q
    args=[zero,p,p*r,g*p*p,j*p*p,A,B,8*P,8*Q,Y27,A,B,chi]
    def coef(f,n):return C.from_dict({(0,)+k[1:]:v for k,v in f.to_dict().items() if k[0]==n})
    v=[coef(raw[i].compose(*args,ctx=C),n) for i,n in [(0,3),(1,3),(3,3),(2,2),(4,2)]]
    assert v[0]==4*(r**3*a-g+a) and v[1]==4*(r**3*b-j+b)
    assert v[3]==2*(j-6*b)
    assert v[4]==2*(B*g+A*j-12*P*b-12*Q*a-12*a*b)
    assert (v[2]-l*v[0]-k*v[1]).compose(p,r,6*a,6*b,P,Q,a,b)==-160*a*b


def mean_guard():
    C=fmpq_mpoly_ctx.get(('s','P','Q','a','b'))
    s,P,Q,a,b=C.gens();one=C.constant(1);zero=C.constant(0)
    A=2*P+a;B=2*Q+b;k=P-3*a/2;l=Q-3*b/2
    chi=-15*a*b/2+P*B+Q*A-2*P*Q
    cr=[one,zero,A,B,s,chi,(A-k)*s,(B-l)*s]+[zero]*5
    yr=[one,zero,8*P,8*Q,zero,56*P*Q-30*a*b]+[zero]*7
    rat=[];mean=[]
    for j in range(13):
        rat.append(yr[j]-sum((cr[i]*rat[j-i] for i in range(1,j+1)),zero))
        mean.append(one if not j else (rat[j]-sum((mean[i]*mean[j-i] for i in range(1,j)),zero))/2)
    def head(f):
        return C.from_dict({(0,)+m[1:]:c for m,c in f.to_dict().items() if m[0]==2})
    assert head(mean[10]-k*mean[8])==3*a/2 and head(mean[11]-l*mean[8])==3*b/2


def finite_tail():
    from flint import fmpq_poly
    from functools import reduce
    from quartic_scale_jet import div_monic_z,coeff
    C=fmpq_mpoly_ctx.get(('z','r','b','u','v'))
    z,r,b,u,v=C.gens();one=C.constant(1);zero=C.constant(0)
    d=z**3-z**2/2+r*z+b
    Q,rem=div_monic_z(C,z**8,d);beta=coeff(C,rem,0,2)
    F=-z*z/2-z/2-3*r/2
    eq,er=div_monic_z(C,-(F+u)*Q,d)
    oq,ore=div_monic_z(C,-(F+v)*Q,d)
    _,mix=div_monic_z(C,-30*z**6+(21*z/2-15*one/4)*Q-(F+u)*oq-(F+v)*eq,d)
    f=[coeff(C,er,0,1)-beta,coeff(C,ore,0,1)-beta,coeff(C,ore,0,2)]+[coeff(C,mix,0,i)+(15*beta/2 if i==0 else 0) for i in range(3)]
    p=f[1].derivative(4);a=f[1].subs({4:0});c=256*r**3-48*r*r+8*r-1
    def line(h):
        h=h.compose(z,r,b,v,v);n=int(h.degrees()[4])
        g=sum((C.from_dict({idx[:4]+(0,):val})*(-a)**idx[4]*p**(n-idx[4]) for idx,val in h.to_dict().items()),zero)
        while not g%p:g=g//p
        return g
    plane=[line(h) for h in f[2:]]
    gcd=lambda rows:reduce(lambda g,h:g.gcd(h),rows)
    assert (gcd(plane[0].resultant(h,2) for h in plane[1:])/c**2).is_constant()
    assert (p.resultant(a,2)/c).is_constant()
    cu=fmpq_poly([-1,8,-48,256])
    assert len(cu.factor()[1])==1
    def inv(h):
        aa=fmpq_poly([h.to_dict().get((0,i,0,0,0),0) for i in range(3)])
        g,s,_=aa.xgcd(cu);assert g==1
        return sum((r**i*x for i,x in enumerate(s)),zero)
    def rem(x,y):
        x=x%c
        n=y.degrees()[2]
        def leading(f,j):return C.from_dict({(0,idx[1],0,0,0):v for idx,v in f.to_dict().items() if idx[2]==j})
        i=inv(leading(y,n))
        while x and x.degrees()[2]>=n:
            k=x.degrees()[2]
            x=(x-y*i*leading(x,k)*b**(k-n))%c
        return x
    def kgcd(g,h):
        while h:g,h=h,rem(g,h)
        return g
    kb=reduce(kgcd,[h%c for h in plane])
    b0=3*r*r/2-3*r/4+one/32
    assert kb.degrees()[2]==1 and not kb.compose(z,r,b0,u,v)%c
    def at(h):return h.compose(z,r,b0,u,v)%c
    assert not at(p)
    v0=(-at(f[2]).subs({4:0})*inv(at(f[2].derivative(4))))%c
    j11=at(f[5]).compose(z,r,b,u,v0)%c
    u0=(-j11.subs({3:0})*inv(j11.derivative(3)))%c
    last=at(f[3]).compose(z,r,b,u0,v0)%c
    assert last and last.gcd(c).is_constant()
    print("Finite weak angle: the sole residual cubic forces the zero pivot, and its last mixed slot is a unit.")


if __name__=='__main__':
    support()
    high()
    low()
    finite_tail()
    mean_guard()
    print("Separate theta*r from pr exactly; the mixed linear residue is 2*n and the cubic correction is -160*a*b.")
