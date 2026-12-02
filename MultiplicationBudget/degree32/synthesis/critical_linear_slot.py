"""Critical sixth and odd-slot coefficients at delta^2 / Q^3 finite."""
from flint import fmpq_mpoly_ctx


def rows():
    ctx=fmpq_mpoly_ctx.get(("Q","u","v","m","S","G","y1"))
    Q,u,v,m,S,G,y1=ctx.gens()
    zero,one=ctx.constant(0),ctx.constant(1)
    tag2=m*Q**3
    def term(a,b,i,j):
        return a*b*(tag2 if i%2 and j%2 else 1)
    def add(*fs):
        return [sum((f[j] for f in fs if j<len(f)),zero) for j in range(max(map(len,fs)))]
    def times(a,f):
        return [a*c for c in f]
    def mul(a,b,cut):
        return [sum((term(c,b[k-i],i,k-i) for i,c in enumerate(a) if 0<=k-i<len(b)),zero)
                for k in range(cut+1)]
    def series(a,b,n,square=False):
        out=[one]
        for k in range(1,n+1):
            first=a[k] if k<len(a) else zero
            ds=out if square else b
            z=first-sum((term(c,out[k-j],j,k-j) for j,c in enumerate(ds) if 0<j<=k),zero)
            out.append(z/2 if square else z)
        return out
    def div(f,d):
        f=f[:];out=[zero]*(len(f)-len(d)+1)
        for i in reversed(range(len(out))):
            out[i]=f[i+len(d)-1]
            for j,c in enumerate(d):
                f[i+j]-=term(out[i],c,i,j)
        return out,f[:len(d)-1]
    C=[one,zero,one,zero,S,zero,G,one,zero]; Y=[one]+[zero]*32
    W=series(series(Y,C,17),[],17,True); H=series(mul(C,C,17),W,17)
    T=series(W,C,17); Jstar=series(C,W,17)
    assert W[13]==35*one/32-15*S/8+3*G/4
    assert 2*W[13]==-T[6]
    assert (-T[9]+T[6]*Jstar[3]+T[7]*Jstar[2])/2==-3*one
    assert H[9]-H[6]*Jstar[3]-H[7]*Jstar[2]==0
    assert H[7]==5*one/2
    assert W[14].derivative(3)==3*Q**3/8
    D=add(W[:13][::-1],times(Q,C[::-1]),times(Q*Q/2,H[:5][::-1]))
    V,aux=div(Y[::-1],mul(D,D,24))
    JJ,E0=div(aux,D)
    M=div(D,V)[0]
    cm=div(mul(M,JJ,15),D)[1][11]
    assert cm.degrees()[0]<=0 and E0[11].derivative(3)==Q**3/8
    assert JJ[9]==-5*Q and JJ[10].degrees()[0]==2
    D=add(D,times(u*Q**2,M),[v*Q**3,-5*Q/4,-3*m*Q*Q/8+y1*Q])
    n=div(Y[::-1],D)[1];n=add(n,times(-n[8],V))
    result=[]
    for j,k in [(9,4),(7,4),(6,6),(11,3),(5,5),(3,5)]:
        f=n[j]
        assert f.degrees()[0]<=k
        g=ctx.from_dict({(0,)+ex[1:]:v for ex,v in f.to_dict().items() if ex[0]==k})
        result.append(g)
    return ctx,result


if __name__=="__main__":
    ctx,p=rows()
    Q,u,v,m,S,G,y1=ctx.gens()
    assert p[3]==-13*m/16
    assert p[0]==3*u*u/2+9*u/2+5*v/2-ctx.constant(3)/8
    assert p[1].subs({3:0})==(-36*u*u+36*u-15+20*v)/8
    assert p[2].subs({3:0})==4*u**3-7*u-4*v+1
    assert p[4].subs({3:0})==(84*u*u-44*u+(48*u-8)*v+1)/16
    print("With both even head slots free, the sole leading guard is 35-60*S+24*G.")
    print("The eleventh slot is -13*m/16 independently of both free shifts.")
    print("The pure three-odd contribution is 1/8 and the quartic-shift coefficient has no order-Q term.")
