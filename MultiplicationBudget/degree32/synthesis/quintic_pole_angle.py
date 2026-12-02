"""Ordinary first two subleading equations for a pole on the cubic input scale."""
from quintic_finite_angle import fmpq_mpoly_ctx


def compute(critical=False):
    ring=fmpq_mpoly_ctx.get(("Q","h","ih","u","v","d"))
    q,h,ih,u,v,d=ring.gens();one,zero=ring.constant(1),ring.constant(0)
    def nt(p):return p%(h*ih-1)
    def add(*fs):
        return [sum((f[j] for f in fs if j<len(f)),zero) for j in range(max(map(len,fs)))]
    def times(a,f):return [nt(a*c) for c in f]
    def mul(f,g,n):return [nt(sum((v*g[j-i] for i,v in enumerate(f) if 0<=j-i<len(g)),zero)) for j in range(n+1)]
    def series(f,g,n,square=False):
        out=[one]
        for k in range(1,n+1):
            ds=out if square else g
            v=(f[k] if k<len(f) else zero)-sum((ds[j]*out[k-j] for j in range(1,min(k+1,len(ds)))),zero)
            out.append(nt(v/2 if square else v))
        return out
    def div(f,g):
        f=f[:];a=[zero]*(len(f)-len(g)+1)
        for i in reversed(range(len(a))):
            a[i]=f[i+len(g)-1]
            for j,t in enumerate(g):f[i+j]=nt(f[i+j]-a[i]*t)
        return a,f[:len(g)-1]
    G=5*one/6 if critical else (5-h)/6
    C=[one,zero,zero,one,zero,zero,G,zero,zero];Y=[one]+[zero]*32
    W=series(series(Y,C,17),[],17,True);H=series(mul(C,C,17),W,17);T=series(W,C,17)
    tau=5*ih/2
    y1,z1=nt((-H[6]+tau*T[6])/2),nt((-H[7]+tau*T[7])/2)
    D=add(W[:13][::-1],times(q,C[::-1]),times(q*q/2,H[:5][::-1]))
    V=div(Y[::-1],mul(D,D,24))[0]
    if critical:
        M=div(D,V)[0]
        actual=add(D,times(u*q*q,M),[v*q**3,4*q*q,d*q*q])
    else:
        actual=add(D,[q**3/4,q*z1,q*y1])
    n=div(Y[::-1],actual)[1];n=add(n,times(-n[8],V))
    if critical:
        for j,k,expected in [(7,5,2*v-19),(6,6,-3*u*u-9*u-4*v+5*one/4)]:
            terms=n[j].to_dict()
            def coeff(power,dy):
                return ring.from_dict({(0,0,0,idx[3],idx[4],0):c for idx,c in terms.items()
                          if idx[0]==power and idx[5]==dy})
            assert coeff(k,1)==expected
            assert coeff(k-1,2)==0
        print("At gamma=5/6 the two surviving coefficients force v=19/2 and (u+3/2)^2=-10.")
        return
    out=[]
    for j,k in [(7,4),(6,5)]:
        assert n[j].degrees()[0]<=k
        out.append(ring.from_dict({(0,)+idx[1:]:v for idx,v in n[j].to_dict().items() if idx[0]==k}))
    assert nt(out[0]*192*h)==40*h*h-458*h-375
    assert nt(out[1]*384*h)==4*h*h+280*h+75
    assert nt(out[0]*192*h).gcd(nt(out[1]*384*h)).degrees()==(0,0,0,0,0,0)
    print("Seventh and sixth next-order coefficients have coprime polynomials in 5-6*gamma.")

if __name__=="__main__":
    compute()
    compute(critical=True)
