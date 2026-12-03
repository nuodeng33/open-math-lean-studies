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
    # The late linear outputs need no prior coordinate bounds.
    from even_axis_binary_32 import normalized_rows
    W0,raw=normalized_rows()
    v0,c0,b0,a0,t0,e0,l0,g0,s0,k0=W0.gens()
    readout=3*b0-3*a0-1
    assert raw[1].derivative(9)==-readout and raw[7].derivative(6)==readout
    assert all(raw[1].degrees()[i]<=0 for i in (4,6,7))
    assert all(raw[7].degrees()[i]<=0 for i in (4,7,9))
    assert raw[3].degrees()[7]==1 and raw[3].degrees()[4]==1
    assert raw[3].derivative(7).derivative(4)==W0.constant(1)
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


def open_middle():
    from even_axis_null_fifteen import native
    # All calculations retain arbitrary a,B,Q and both initially free angles.
    Z,_,p,_=native_system(0)
    J,C,B,A,T,E,L,H,S,K=Z.gens()
    F=nmod_mpoly_ctx.get(Z.names(),2)
    j,c,b,a,t,e,l,h,s,k=F.gens();q=1+e
    def red(poly,order=0):
        assert all(int(n)%2**order==0 for n in poly.to_dict().values())
        return F.from_dict({m:int(n)//2**order%2 for m,n in poly.to_dict().items()})
    at_zero={4:0};at_origin={0:0,4:0,7:0}
    assert red(p[3].derivative(4))==h and red(p[4].derivative(4))==q*j+h
    assert red(p[3].subs(at_origin))==c*c*l
    assert red(p[4].subs(at_origin))==c*c*(b*q+l)
    assert red(p[5].subs(at_zero))==c*c*h
    assert not red(p[5].subs(at_origin),1) % (c*c)
    assert red(p[5].derivative(4),2)==c*l+(a+1)*h
    # Stronger exact expansions permit Q to be nonunit throughout delta<1.
    assert red(p[0].subs(at_zero)-J*C*C,1)==a**4*j+a*(b+1)*c*c
    assert red(p[5].subs(at_zero)-H*C*C,1)==a**4*h+a*(q+l)*c*c
    assert p[5].degrees()[7]==1

    _,f=native()
    g=list(map(red,f))
    assert g[3]==c*c*a*a+t*(b*a*q+b*h+a**3)
    assert g[4]==j*b*t*q+c*c*(b*b*q+a*a)+t*(b*b*a*q+b*h+a**3)
    assert g[0]==c*((j+b*a+a)*c+b*t)
    v=list(F.gens())
    v[4]=v[1]=F.constant(0)
    assert g[2].compose(*v)==b*(j+a*(b+1))*(h+a*q)+j*a**3+a**4
    # At the remaining d=0 centre the second row equals a^4 B.
    ring=Laurent(2)
    av,bv,tv,qv,ib,_,_=ring.ring.gens()
    zero=ring.ring.constant(0)
    point=[av*(bv+1),zero,bv,av,zero,qv-1,zero,av*qv+av**3*ib,zero,zero]
    reduced_at_c_and_t_zero=g[2].subs({1:0,4:0})
    assert all(reduced_at_c_and_t_zero.degrees()[i]<=0 for i in (6,8,9))
    assert ring.eval(f[2],point)==ring.reduce(av**4*bv)
    print("Every point of the open interval 0<delta<1 contradicts the residual a^4*B, including at even local degree.")


def middle_readout_pivot():
    # Q may vanish; choose the eighth row and first row to solve K, J
    # after H and S, instead of using the Q-Jacobian column.
    pol=annulus()
    from even_axis_weight_64 import Laurent as FourVariableLaurent
    W=FourVariableLaurent(('a','b','u','q'),16)
    a,b,u,q,ia,ib,iu,iq=W.ring.gens()
    c=a*a*(a+1)*ib+a*(a+1)+b
    j=a*(b+1);h=a*q+a**3*ib
    x=[j,c,b,a,u,q-1,W.ring.constant(0),h,a**4,u*a**5]
    x[6]=W.bit(W.red(W.eval(pol[7],x)*ib**2),0)
    piv=[(3,7,ib),(2,8,ib),(8,9,ia**2),(1,0,iu*ia**4),(0,1,ib),(7,6,ib**2)]
    for ix,(i,j,inv) in enumerate(piv):
        assert W.bit(W.red(W.eval(pol[i].derivative(j),x)*inv),0)==W.ring.constant(1)
        assert all(not W.bit(W.eval(pol[i].derivative(k),x),0) for _,k,_ in piv[ix+1:])
        assert not W.bit(W.eval(pol[i],x),0)
    for k in (1,2):
        for i,j,inv in piv:
            err=W.bit(W.eval(pol[i],x),k)
            x[j]+=2**k*W.bit(W.red(inv*err),0)
        assert all(not W.bit(W.eval(pol[i],x),k) for i,_,_ in piv)
    e,s,f,n=[W.eval(pol[i],x) for i in (4,5,6,9)]
    assert all(not any(m[7] for m in g.to_dict()) for g in x+[e,s,f,n])
    assert W.bit(n,2)==W.bit(W.red(a*a*(a+b)**2),0)
    g=W.bit(e,1).subs({3:0})
    assert g==W.bit(W.red(a**5*b*u*(a**3*u+1)),0)
    d=W.bit(W.red(f-s),1).subs({3:0})
    # Now Q = 0, B = a, u = a⁻³ in the residue field.
    data={}
    for m,v in d.to_dict().items():
        power=int(m[0]+m[1]-m[4]-m[5]-3*(m[2]-m[6]))
        data[power]=(data.get(power,0)+int(v))%2
    assert {k for k,v in data.items() if v}=={4}
    print("At delta=1, Q nonunit and J=O(2), the readout pivots force a^4=0.")


if __name__=="__main__":
    main()
    open_middle()
    middle_readout_pivot()
