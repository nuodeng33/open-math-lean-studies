"""Ordinary (non-dual) quotient chart for a finite cubic-scale half-difference."""
from flint import fmpq_mpoly_ctx,fmpq


def equations():
    Ctx=fmpq_mpoly_ctx.get(("w","j","h","i","u","v"))
    w,re,w0,ih,u,v=Ctx.gens()
    G=(5-w0)/6
    zero,one=Ctx.constant(0),Ctx.constant(1)
    def nt(p):return (p%(w*re-1))%(w0*ih-1)
    def add(*fs):
        return [sum((f[j] for f in fs if j<len(f)),zero) for j in range(max(map(len,fs)))]
    def times(a,f):return [nt(a*c) for c in f]
    def mul(f,g,n):return [nt(sum((z*g[k-i] for i,z in enumerate(f) if 0<=k-i<len(g)),zero)) for k in range(n+1)]
    def series(f,g,n,sqrt=False):
        a=[one]
        for k in range(1,n+1):
            ds=a if sqrt else g
            z=(f[k] if k<len(f) else zero)-sum((ds[j]*a[k-j] for j in range(1,min(k+1,len(ds)))),zero)
            a.append(nt(z/2 if sqrt else z))
        return a
    def div(f,g):
        f=f[:];out=[zero]*(len(f)-len(g)+1)
        for i in reversed(range(len(out))):
            out[i]=f[i+len(g)-1]
            for j,t in enumerate(g):f[i+j]=nt(f[i+j]-out[i]*t)
        return out,f[:len(g)-1]
    Y=[one]+[zero]*32
    C=[one,zero,zero,one,zero,zero,G,zero,zero]
    W=series(series(Y,C,17),[],17,True);T=series(W,C,17)
    H=series(mul(C,C,17),W,17);J=series(C,W,17)
    sigma=(-T[9]+T[6]*J[3]+T[7]*J[2])/2
    assert sigma==w0/2 and H[9]-H[6]*J[3]-H[7]*J[2]==-5*one/2
    t=5*w*w*ih/2
    y=nt(re*(-W[14]-w*w*H[6]/2+t*T[6]/2))
    z=nt(re*(-W[15]-w*w*H[7]/2+t*T[7]/2))
    D=add(W[:13][::-1],times(w,C[::-1]),times(w*w/2,H[:5][::-1]))
    V=div(Y[::-1],mul(D,D,24))[0];M=div(D,V)[0]
    source=add(D,times(u,M),[v,z,y])
    _,r=div(Y[::-1],source)
    r=add(r,times(-r[8],V))
    ring=fmpq_mpoly_ctx.get(("w","h","u"))
    def lift(p):
        return ring.from_dict({(a,b,k):c for (a,j,b,i,k,n),c in p.to_dict().items()})
    rows=[]
    for k in (11,9,7,6,5,3):
        n=nt(r[k]*w**4*w0**4)
        assert n.degrees()[1:4:2]==(0,0) and n.degrees()[5]<=1
        a,b=n.subs({5:0}),n.derivative(5)
        rows.append((lift(a),lift(b)))
    return ring,rows


def main():
    ring,rows=equations()
    w,h,u=ring.gens()
    plane=fmpq_mpoly_ctx.get(("t","h"))
    _,H=plane.gens()
    g9=3072*w**3-20*h*h+60*h+11
    g7=(2*h-3)*(2*h+5)
    for i,guards,expected in [
        (2,[w,h,2*h-3,2*h+5],(2*H-3)**2*(2*H+5)**2),
        (1,[w,h,g9],(20*H*H-60*H-11)*(2080*H**5-34560*H**4+125208*H**3-206108*H**2+135000*H+84375))
    ]:
        a,b=rows[i]
        slope_unit=(w**3*h**4*g9 if i==1 else w**5*h**3*g7)
        assert not b%slope_unit and not slope_unit%b
        rs=[b*c-a*d for j,(c,d) in enumerate(rows) if j!=i]
        eq=[]
        for r in rs[1:]:
            f=rs[0].resultant(r,2)
            for g in guards:
                while not f%g:
                    f=f//g
            assert all(k==0 and a%3==0 for (a,b,k) in f.to_dict())
            eq.append(plane.from_dict({(a//3,b):c for (a,b,k),c in f.to_dict().items()}))
        result=eq[0].resultant(eq[1],0)
        for r in eq[2:]:
            result=result.gcd(eq[0].resultant(r,0))
        assert not result%expected and not expected%result
        if i==1:
            assert expected.subs({1:fmpq(3,2)}) and expected.subs({1:fmpq(-5,2)})

    for val,cube in [(fmpq(3,2),fmpq(-7,384)),(fmpq(-5,2),fmpq(11,128))]:
        def red(f):
            return f.subs({1:val})%(w**3-cube)
        assert not red(g9) and not red(g7)
        f,g=red(rows[0][0]),red(rows[1][0])
        assert not red(rows[0][1]) and not red(rows[1][1])
        assert red(f.resultant(g,2)).gcd(w**3-cube).degrees()==(0,0,0)
        assert red(rows[4][1]).gcd(w**3-cube).degrees()==(0,0,0)
        assert (red(rows[3][1].derivative(2)) or red(rows[5][1].derivative(2))).gcd(w**3-cube).degrees()==(0,0,0)
    print("Finite nonzero half-difference on the cubic scale: no point on either unit-pivot chart or at either common pivot zero.")


if __name__=="__main__":
    main()
