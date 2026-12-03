"""Native high equations and true remainder rows on the sigma-zero unit chart."""
from flint import fmpq_mpoly_ctx
def axes(which, raw=False):
    C=fmpq_mpoly_ctx.get(("q","i","b","s","u","a","x"))
    q,inv,b,s,u,a,x=C.gens()
    one,zero=C.constant(1),C.constant(0)
    unit=q*inv-1
    def norm(f):return f%unit
    def times(z,f):return [norm(z*c) for c in f]
    def add(*ff):return [sum((f[i] for f in ff if i<len(f)),zero) for i in range(max(map(len,ff)))]
    def product(x,y,i,j):return x*y*(b if i%2 and j%2 else one)
    def mul(f,g):
        out=[zero]*(len(f)+len(g)-1)
        for i,h in enumerate(f):
            for j,c in enumerate(g):out[i+j]+=product(h,c,i,j)
        return list(map(norm,out))
    def div(f,g):
        rem=f[:];n=len(g)-1
        quo=[zero]*(len(f)-n)
        for i in reversed(range(len(quo))):
            c=rem.pop();quo[i]=c
            for j in range(n):rem[i+j]=norm(rem[i+j]-product(c,g[j],i,j))
        return quo,rem
    def series(f,g,n,square=False):
        p=[one]
        for k in range(1,n+1):
            den=p if square else g
            c=(f[k] if k<len(f) else zero)-sum((product(den[j],p[k-j],j,k-j) for j in range(1,min(k+1,len(den)))),zero)
            p.append(norm(c/2 if square else c))
        return p
    Ttotal=(30*s+5*b-10)/8
    if which==6:
        T6,T5=zero,Ttotal
    elif which==5:
        T6,T5=Ttotal,zero
    elif which is None:
        T6,T5=u,Ttotal-u
    else:
        raise ValueError("choose gap 5, gap 6, or the full curve")
    cv=[one,zero,one,one,s,5*one/2,(-35*one/16+15*s/4+15*b/8-T6)*2/3,
        (45*one/16+15*s/4-T5)*2/3,zero]
    xn=[zero]*32+[one]
    W=series(series(xn[::-1],cv,17),[],17,True)
    T=series(W,cv,17); H=series(mul(cv,cv),W,17)
    assert (T[6],T[7])==(T6,T5)
    sigma=-(T[9]-3*T[6]/2-3*T[7]/2)/2
    assert sigma==0
    gap=W[13]+5*q*q
    eta2=-W[14]-q*q*H[6]/2;eta1=-W[15]-q*q*H[7]/2
    phi=W[17]+q*q*H[9]/2+3*(eta2+eta1)/2
    cc=cv[::-1]
    D0=add(W[:13][::-1],times(q,cc),times(q*q/2,H[:5][::-1]))
    V,_=div(xn,mul(D0,D0));M,_=div(D0,V)
    if which==6:
        y,z=norm(eta2*inv),x
    elif which==5:
        y,z=x,norm(eta1*inv)
    else:
        y,z=norm(eta2*inv)+x*T6,norm(eta1*inv)+x*T5
    def low(c):
        D=add(D0,times(a,M),[c,z,y])
        _,r=div(xn,D)
        return [norm(r[j]-(V[j]*r[8] if j<len(V) else zero)) for j in (11,10,9,7,6,5,3)]
    f=low(zero)
    slopes=add(low(one),times(-1,f))
    assert slopes[0]==20*q
    rr=[norm((slopes[0]*v-f[0]*g)*q**4) for v,g in zip(f[1:],slopes[1:])]
    assert all(p.degrees()[1]==0 for p in rr)
    if raw:
        return C,gap,phi,rr
    Q=C.from_dict({e:v for e,v in (gap/5).to_dict().items() if e[0]==0})
    eq=q*q+Q
    phi=phi%eq
    rr=[f%eq for f in rr]
    f=rr[2]-rr[0]-rr[1]
    cross=rr[0]*T5-rr[1]*T6
    if which is not None:
        assert f.degrees()[5:]==(1,1) and not f.derivative(5).derivative(6)
    else:
        assert f.degrees()[5]==1 and cross.degrees()[5]==1
        assert not cross.derivative(5).derivative(6)
    if which is None:
        cubics=[set(e[5:] for e in row.to_dict() if sum(e[5:])>=3) for row in (rr[0],rr[3])]
        assert cubics[0]=={(0,3)} and all(sum(m)==3 for m in cubics[1])
        coeff_x3=rr[0].derivative(6).derivative(6).derivative(6)/6
        coeff_a3=rr[3].derivative(5).derivative(5).derivative(5)/6
        assert coeff_x3==(-4*q**4*T6**2*T5)%eq
        assert coeff_a3==(80*q**5)%eq
    assert phi.derivative(3).derivative(3).derivative(3)/6==25*one/4
    return C,eq,phi,rr,f,cross
