"""Two independent degree-16 residue obstructions for a balanced q=0 head."""
from flint import fmpq_mpoly_ctx,nmod_poly


def coefficients():
    C=fmpq_mpoly_ctx.get(('b','s','u','v','t'))
    b,s,u,v,t=C.gens()
    zero,one=C.constant(0),C.constant(1)
    def series(c2,c1,jmax):
        c={2:one,3:one,4:s,5:5*one/2,6:c2,7:c1,8:t}
        inv,W,T=[one],[one],[one]
        def prod(f,g,i,j):
            return f*g*(b if i%2 and j%2 else 1)
        for j in range(1,jmax+1):
            inv.append(-sum((prod(a,inv[j-i],i,j-i) for i,a in c.items() if i<=j),zero))
            W.append((inv[j]-sum((prod(W[i],W[j-i],i,j-i) for i in range(1,j)),zero))/2)
            T.append(W[j]-sum((prod(a,T[j-i],i,j-i) for i,a in c.items() if i<=j),zero))
        return W,T
    _,T0=series(zero,zero,7)
    W,T=series((T0[6]-u)*2/3,(T0[7]-v)*2/3,17)
    assert (T[6],T[7])==(u,v)
    assert W[13]==-5*b*s/4-15*b/8-15*s**2/4+5*s/2+u*v/3+21*one/64
    assert W[14].derivative(4)==-u/2 and W[15].derivative(4)==-v/2
    return C,[W[j] for j in (13,14,15,17)]


def numerator(C,f,i,n,d):
    if not f:return C.constant(0)
    deg=int(f.degrees()[i]);out=C.constant(0)
    for mon,c in f.to_dict().items():
        e=list(mon);j=e[i];e[i]=0
        out+=C.from_dict({tuple(e):c})*n**j*d**(deg-j)
    if any(d.degrees()):
        while out:
            q,r=divmod(out,d)
            if r:break
            out=q
    return out


def main():
    C,rows=coefficients()
    b,s,u,v,t=C.gens()
    for idx,p in [(2,73),(3,31)]:
        ff=[r.subs({idx:0}) for r in rows]
        den=ff[0].derivative(0);num=-ff[0].subs({0:0})
        assert den==-(2*s+3)*5/8 and num.gcd(den)==1
        # b != 0 implies the quadratic numerator in this substitution is a unit.
        assert num*64==240*s**2-160*s-21
        first,solve,last=[numerator(C,f,0,num,den) for f in ff[1:]]
        if idx==3:first,solve=solve,first
        assert not first.derivative(4) and solve.degrees()[4]==1
        pivot=solve.derivative(4)
        quotient=numerator(C,last,4,-solve.subs({4:0}),pivot)
        res=first.resultant(quotient,5-idx)
        units=[2*s+3,num]
        for f in units:
            while True:
                q,r=divmod(res,f)
                if r:break
                res=q
        assert res.degrees()==(0,16,0,0,0)
        # Clear scalar denominators to a primitive integer polynomial.
        poly=res.factor()[1]
        assert len(poly)==1 and poly[0][1]==1
        r=poly[0][0].to_dict()
        assert all(c.denominator==1 for c in r.values())
        rp=nmod_poly([int(r.get((0,i,0,0,0),0)) for i in range(17)],p)
        assert rp.degree()==16 and [(f.degree(),e) for f,e in rp.factor()[1]]==[(16,1)]
        print("axis",('T6' if idx==2 else 'T5'),"residual S degree 16, irreducible modulo",p)
    # If both T6 and T5 vanish we have no t-pivot. Eliminate directly
    # without a division by that pivot.
    ff=[f.subs({2:0,3:0}) for f in rows[:3]]
    assert all(not f.derivative(4) for f in ff)
    assert ff[0].resultant(ff[1],1).gcd(ff[0].resultant(ff[2],1))==1
    print("T6=T5=0: simultaneous first three gaps impossible over the algebraic closure")


if __name__=='__main__':
    main()
