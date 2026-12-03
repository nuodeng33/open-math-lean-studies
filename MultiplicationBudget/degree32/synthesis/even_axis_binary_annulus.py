"""A single regular chart for every positive t weight past the first open interval."""
from even_axis_binary_neighbours import native_system, Laurent, expanded
from flint import nmod_mpoly_ctx


def annulus():
    Z,_,rows,_=native_system(1)
    J,C,B,A,U,E,L,H,S,K=Z.gens()
    # In the delta=1 source insert T=1/u, and use S=2-2a+u*s1.
    # Clear the actual T-degree in each row, then only common 2 and u factors.
    sub=[2*J,2*C,B,A,U,E,L,2*H,2*(1-A)+U*S,2*K]
    out=[]
    for p in rows:
        degree=p.degrees()[4]
        swapped=Z.from_dict({m[:4]+(degree-m[4],)+m[5:]:coeff for m,coeff in p.to_dict().items()})
        f=swapped.compose(*sub)
        power=f.degrees()[6]
        P=Z.constant(0)
        for m,val in f.to_dict().items():
            e=list(m);d=e[6];e[6]=0;e[2]+=power-d
            P+=Z.from_dict({tuple(e):val})*(A*A+2*B*L)**d
        content=min((abs(int(c))&-abs(int(c))).bit_length()-1 for c in P.to_dict().values())
        udegree=min(m[4] for m in P.to_dict())
        out.append((P//(2**content))//(U**udegree))
    return out


def main():
    Z,_,r,_=native_system(0)
    J,C,B,A,T,E,L,H,S,K=Z.gens()
    F=nmod_mpoly_ctx.get(Z.names(),2)
    def reduced(p,n=0):
        assert all(int(v)%2**n==0 for v in p.to_dict().values())
        return F.from_dict({m:int(v)//2**n%2 for m,v in p.to_dict().items()})
    j,c,b,a,t,e,l,h,s,k=F.gens()
    # Raw F0 = A0 + 4*T*A1, where J,H have already been divided by 2.
    x=list(Z.gens());x[0]=2*J;x[7]=2*H
    even=r[0].compose(*x)
    p0=even.subs({4:0});p1=even.derivative(4)
    assert not reduced(p0,1) % (c*c) and reduced(p1,2)==b*c
    assert reduced(r[3].derivative(4))==h and reduced(r[4].derivative(4))==(1+e)*j+h
    assert reduced(r[7])==b*l+a*a and reduced(r[1])==j*s+b*k
    odd=r[2].compose(*x)
    reduced(odd.subs({4:0}),2)  # raises if any coefficient fails divisibility by 4
    assert odd.derivative(4)==40*(2*A+S-2)

    pol=annulus()
    pivrows=(3,4,0,2,1,7);idx=(7,0,1,8,9,6)
    monomials=(b,b*(e+1),b,b,b,b*b)
    for step,(i,j,pivot) in enumerate(zip(pivrows,idx,monomials)):
        f=reduced(pol[i])
        assert f.degrees()[j]==1 and f.derivative(j)==pivot
        assert all(f.degrees()[z]<=0 for z in idx[step+1:])

    R=Laurent(32)
    a,b,u,q,ib,iu,iq=R.ring.gens();zero=R.ring.constant(0)
    vals=[zero,zero,b,a,u,q-1,zero,zero,zero,zero]
    inverses=[ib,ib*iq,ib,ib,ib,ib**2]
    for j in range(4):
        for i,k,iv in zip(pivrows,idx,inverses):
            h=R.bit(R.eval(pol[i],vals),j)
            vals[k]+=2**j*R.bit(R.reduce(iv*h),0)
        assert all(not R.bit(R.eval(pol[i],vals),j) for i in pivrows)
    r5,r6,r8,r9=[R.eval(pol[j],vals) for j in (5,6,8,9)]
    diff=R.reduce(r9-r8)
    assert not any(m[5] for m in diff.to_dict())  # no inverse of u
    assert R.bit(diff,2)==R.bit(R.reduce(a*a*(a+b)**2),0)
    lift=expanded(diff,R.mod)
    assert all(int(co)%8==0 for co in lift.to_dict().values())
    corner=lift.subs({1:0,3:0,4:0})
    expected={(i,0,0,0,0,0,0,0):1 for i in (2,3,4)}
    assert {m:int(co)//8%2 for m,co in corner.to_dict().items() if int(co)//8%2}==expected
    def close_small(f,level):
        w=expanded(R.reduce(f),R.mod)
        assert all(int(co)%2**level==0 for co in w.to_dict().values())
        return w.context().from_dict({m:int(co)//2**level%2 for m,co in w.subs({3:0,4:0}).to_dict().items()})
    other=close_small(r6-r5,1)
    aa,uu,qq,_,_,iaa,iuu,iqq=other.context().gens()
    assert other==aa**5*uu*(aa**5*uu+aa**4*uu+aa*qq+aa+qq)
    assert close_small(r8,1)==aa**9*uu**2*(aa**4*uu*iqq+aa*iqq+1)
    print("For every delta>1, five small shifts and a recentered sixth solve with no inverse of u=1/(2*T32).")
    print("The terminal numerator divided by eight forces a primitive cube root in the residue field.")


if __name__=="__main__":
    main()
