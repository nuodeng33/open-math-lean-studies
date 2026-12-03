from flint import fmpq_mpoly_ctx

def rows(translated=True, raw_columns=False):
    R=fmpq_mpoly_ctx.get(('w','iw','a','u','v') if translated else ('w','iw','a','u','v','P','Q','K','L'))
    w,iw,a,u,v=R.gens()[:5];one,zero=R.constant(1),R.constant(0)
    rel=w*iw-1
    def norm(z):return z%rel
    def get(f,i):return f[i] if 0<=i<len(f) else zero
    # Four graded blocks, using the physical x slot to identify their
    # colours. Multiplication survives only for independent odd/even tags.
    def times(h,f):return [norm(h*z) for z in f]
    def product(i,j):
        return (i%4) & (j%4)==0
    def pair(f,g,cut,rev=False):
        return [norm(sum((f[i]*get(g,k-i) for i in range(min(k,len(f)-1)+1)
                          if product(-i if rev else i,i-k if rev else k-i)),zero)) for k in range(cut+1)]
    def add(*fs):return [sum((get(f,i) for f in fs),zero) for i in range(max(map(len,fs)))]
    def series(f,g,n,square=False):
        q=[one]
        for j in range(1,n+1):
            ds=q if square else g
            z=get(f,j)-sum((ds[i]*q[j-i] for i in range(1,min(j+1,len(ds))) if product(-i,i-j)),zero)
            q.append(norm(z/2 if square else z))
        return q
    if translated:
        P=Q=zero;K=L=one
        abs_u,abs_v=u,v
    else:
        P,Q,K,L=R.gens()[5:];abs_u,abs_v=K*u,L*v
    A=2*P+K;B=2*Q+L;k=P-3*K/2;l=Q-3*L/2
    chi=-15*K*L/2+P*B+Q*A-2*P*Q
    C=[one,zero,A,B,one,chi,A-k-2*abs_u/3,B-l-2*abs_v/3,zero]
    Y=[one,zero,8*P,8*Q,zero,56*P*Q-30*K*L]+[zero]*27
    W=series(series(Y,C,17),[],17,True)
    H=series(pair(C,C,17,True),W,17)
    T=series(W,C,17)
    assert T[6]==abs_u and T[7]==abs_v
    eta2=-W[14]-w*w*H[6]/2
    eta1=-W[15]-w*w*H[7]/2
    M=add(W[:13][::-1],times(w*w/2,H[:5][::-1]),[w*a])
    C=C[::-1]
    U=add(times(w,C),times(a,[zero,l,k,zero,one]),[zero,iw*eta1,iw*eta2])
    D=add(M,U)
    if raw_columns:
        # Keep the original ordered divisor's nonconstant low offsets, set
        # its displacement and constant to zero, then divide twice.
        fixed=[value.subs({2:0}) for value in D]
        fixed[1]-=l*fixed[4];fixed[2]-=k*fixed[4];fixed[4]=fixed[0]=zero
        def longdiv(f):
            f=f[:];quot=[zero]*(len(f)-12)
            for i in reversed(range(len(quot))):
                quot[i]=f[i+12]
                for j in range(12):
                    if product(i,j):f[i+j]=norm(f[i+j]-quot[i]*fixed[j])
            return quot,f[:12]
        first,E=longdiv(Y[::-1]);VV,J=longdiv(first)
        # These three slots exceed the octic output's non-free pivots.
        return R,J,((A,B),(K,L))
    def rem(f):
        f=f[:]
        for i in reversed(range(len(f)-12)):
            h=f[i+12]
            for j in range(12):
                if product(i,j):f[i+j]=norm(f[i+j]-h*D[j])
        f=f[:12]
        return add(f,times(-f[8],C))[:12]
    n=rem(Y[::-1])
    g=rem(pair(C,U,16))
    assert not g[11]
    return R,n,g,D

def main():
    from flint import fmpq
    from functools import reduce
    R,n,g,D=rows();w,iw,a,u,v=R.gens()
    C=fmpq_mpoly_ctx.get(('w','a','y'));x,A,Y=C.gens()
    for index in (3,4):
        def lift(f):
            # w is a unit and iw is its inverse.
            dd={}
            for (i,j,b,l,m),c in f.to_dict().items():
                if (l if index==3 else m):
                    continue
                key=(i-j+6,b,m if index==3 else l)
                dd[key]=dd.get(key,0)+c
            return C.from_dict(dd)
        raw=[lift(n[k]) for k in (11,9,6,5,3)]
        mult=[lift(g[k]) for k in (11,9,6,5,3)]
        def remove(f,guard):
            while f and not f%guard:
                f=f//guard
            return f
        eq=remove(raw[0],x)
        den=eq.derivative(2);num=-eq.subs({2:0})
        assert eq==Y*den-num and den.gcd(num).is_constant()
        def plug(f):
            deg=f.degrees()[2]
            return sum((C.from_dict({(i,j,0):v})*num**l*den**(deg-l)
                        for (i,j,l),v in f.to_dict().items()),C.constant(0))
        polys=[plug(f)*den**(1-f.degrees()[2]) for f in raw[1:]]
        cols=[plug(f)*den**(1-f.degrees()[2]) for f in mult[1:]]
        tests=[]
        for pivot in (0,1 if index==3 else 2):
            h=cols[pivot]
            ff=[remove(remove(h*P-polys[pivot]*G,x),den)
                for i,(P,G) in enumerate(zip(polys,cols)) if i!=pivot]
            tests.append(reduce(lambda b,c:b.gcd(c),[ff[i].resultant(ff[j],1) for i,j in ((0,1),(0,2),(1,2))]))
        common=remove(tests[0].gcd(tests[1]),x)
        common=remove(common,2*x-1);assert common and common.is_constant()
        ev=lambda h:h.subs({0:fmpq(1,2),1:2,index:0,7-index:fmpq(12,5)})
        rr=[ev(n[k])*ev(g[j])-ev(n[j])*ev(g[k]) for k in (9,6,5,3) for j in (9,6,5,3)]
        gg=reduce(lambda b,c:b.gcd(c),rr)
        assert (gg/((a+1)**2)).is_constant()
        point={0:fmpq(1,2),1:2,2:-1,index:0,7-index:fmpq(12,5)}
        assert n[3].subs(point)+g[3].subs(point)==0 and g[3].subs(point)
        actual=[h.subs(point) for h in D];actual[0]+=fmpq(1,2)
        assert actual[8]==actual[4]==actual[0]==0
        assert tuple(actual[k] for k in (2,1,6,5))==((4,0,0,fmpq(4,5)) if index==3 else (0,4,fmpq(4,5),0))
        # No unbounded constant: g6 and g5 differ by the nonzero amplitude.
        G0=g[6] if index==3 else g[5];G1=g[5] if index==3 else g[6]
        Y0=v if index==3 else u
        def reduce_w(f):return (f%(w*iw-1))
        G0=G0.subs({index:0});G1=G1.subs({index:0})
        aw=reduce_w((G1-G0).subs({2:0})/Y0)
        rest=reduce_w((g[3].subs({index:0})-5*G0)/Y0)
        r3=reduce_w(rest.compose(w,iw,aw,u,v))
        assert remove(lift(G0),x).gcd(remove(lift(r3),x)).is_constant()
        assert n[6].derivative(2).derivative(2).derivative(2)==24 and n[5].derivative(2).derivative(2).derivative(2)==24
    # Vanishing normalized gaps, t=o(s²). At an unbounded quartic
    # displacement the ninth constant-shift pivot must vanish.
    flat={3:0,4:0}
    def canonical(f):return f%(w*iw-1)
    assert canonical(8*w*w*n[11].subs(flat))==-(4*w*w-5)*(16*w**4+40*w*w+5)
    assert canonical(4*w*g[9].subs(flat))==-(16*w**3-20*w*w-5)
    assert canonical(4*w*g[6].subs(flat))==-(2*w-1)*(4*w**3+5*w+5)
    assert (16*w**3-20*w*w-5).gcd((2*w-1)*(4*w**3+5*w+5)).is_constant()
    assert 16*w**4+40*w*w+5==(4*w*w+5)**2-20
    assert (16*w**3-20*w*w-5).factor()[1]==[(16*w**3-20*w*w-5,1)] or len((16*w**3-20*w*w-5).factor()[1])==1
    print("Both axes: e has no pole, finite-w resultant forces w=1/2 and a=-1; only the two stated suppressed shapes remain.")

if __name__=="__main__":main()
