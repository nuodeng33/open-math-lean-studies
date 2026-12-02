"""Rule out the last unbounded-normalized-readout limit over characteristic zero.

Uses python-flint plus scipy to propose small assignments. Their integer dual
certificates are checked directly before using any resultant-degree upper bound.
"""
from flint import fmpq_mpoly_ctx, fmpq, nmod_mpoly_ctx


def boundary_equations(tail="boundary"):
    C=fmpq_mpoly_ctx.get(('b','s','u','v','t'))
    b,s,u,v,t=C.gens()
    zero,one=C.constant(0),C.constant(1)
    def term(x,y,i,j):
        return x*y*(b if i%2 and j%2 else 1)
    def mul(f,g):
        return [sum((term(f[i],g[j-i],i,j-i) for i in range(len(f))
                    if 0<=j-i<len(g)),zero) for j in range(len(f)+len(g)-1)]
    def div(f,g):
        q=[]; rem=f[:];n=len(g)-1
        for i in reversed(range(len(f)-n)):
            z=rem.pop();q.append(z)
            for j in range(n):rem[i+j]-=term(z,g[j],i,j)
        return q[::-1],rem
    def root(c2,c1,cut):
        c={2:one,3:one,4:s,5:5*one/2,6:c2,7:c1,8:t}
        inv,W,T=[one],[one],[one]
        for j in range(1,cut+1):
            inv.append(-sum((term(z,inv[j-i],i,j-i) for i,z in c.items() if i<=j),zero))
            W.append((inv[j]-sum((term(W[i],W[j-i],i,j-i) for i in range(1,j)),zero))/2)
            T.append(W[j]-sum((term(z,T[j-i],i,j-i) for i,z in c.items() if i<=j),zero))
        return W,T
    _,tmp=root(zero,zero,7)
    c2,c1=(tmp[6]-u)*2/3,(tmp[7]-v)*2/3
    W,T=root(c2,c1,17)
    assert (T[6],T[7])==(u,v)
    octic=[t,c1,c2,5*one/2,s,one,one,zero,one]
    mean=W[:13][::-1]
    q,j=div([zero]*32+[one],octic)
    pi=[x-y for x,y in zip(q,mul(mean,mean))]
    h6,h5,h3=[pi[i]-pi[8]*octic[i] for i in (6,5,3)]
    # Odd coefficient rows are in units of B*A^((weight-3)/2).
    k,l=-3*one/2,-3*one/2
    s4=pi[8] if tail=="degree_two_u" else (l*h6+k*h5-h3)/10
    s2,s1=h6-(k-1)*s4,h5-(l-1)*s4
    _,rem=div(mul([zero,s1,s2,zero,s4],mean),octic)
    f=list(j) if tail=="constant_s" else [x-y for x,y in zip(j,rem)]
    t3=T[9]+T[7]+T[6]
    low=[f[7]]
    if tail in ("boundary","constant_s"):
        low.extend((f[6]*v-f[5]*u,f[6]*t3-f[3]*u))
    elif tail=="linear_u":
        low.append(f[6]*(v*s2-t3*s4)+u*(f[3]*s4-f[5]*s2))
    elif tail=="quadratic_u":
        low.append(f[6]*v*s1-f[5]*(u*s1-t3*s4)-f[3]*v*s4)
    elif tail=="degree_two_u":
        d=s4*t3-u*s1-v*s2
        n=s4*f[3]-s1*f[6]-s2*f[5]
        low.append(2*(d*f[6]-u*n)*(d*f[5]-v*n)
                   -(l*s2+k*s1-5*s4/2-h3)*(s4*d)**2)
    else:
        raise ValueError(tail)
    return C,[W[i] for i in (13,14,15,17)]+low


def divide_units(f,units):
    for d in units:
        while f:
            q,r=divmod(f,d)
            if r:break
            f=q
    return f


def substitute_numerator(C,f,idx,num,den):
    deg=int(f.degrees()[idx]);ans=C.constant(0)
    for e,c in f.to_dict().items():
        exp=list(e);j=exp[idx];exp[idx]=0
        ans+=C.from_dict({tuple(exp):c})*num**j*den**(deg-j)
    return divide_units(ans,[den])


def rational_plane_polys(tail="boundary"):
    C,eq=boundary_equations(tail)
    b,s,u,v,t=C.gens()
    pivot=eq[0].derivative(3)
    assert pivot==u/3
    first=[substitute_numerator(C,f,3,-eq[0].subs({3:0}),pivot) for f in eq[1:]]
    pivot=first[0].derivative(4)
    assert pivot==-u**3/18
    three=[divide_units(substitute_numerator(C,f,4,-first[0].subs({4:0}),pivot),[b,u])
           for f in first[1:]]
    # Never remove 2s+3 without an independent check of that locus.
    at=[f.subs({1:fmpq(-3,2)}) for f in three]
    special=[at[0].resultant(f,0) for f in at[1:]]
    common=special[0]
    for f in special[1:]:common=common.gcd(f)
    assert common==u**8
    polys=[]
    for f in three[1:]:
        e=divide_units(three[0].resultant(f,0),[2*s+3,u])
        # Changing by a nonzero rational factor preserves all zeros.
        scalar,parts=e.factor()
        assert len(parts)==1 and parts[0][1]==1
        polys.append(parts[0][0])
    return polys


def resultant_upper(f,g):
    from scipy.optimize import linear_sum_assignment
    import numpy as np
    m,n=int(f.degrees()[2]),int(g.degrees()[2])
    N=m+n
    weights={}
    for poly,offset,count in ((f,0,n),(g,n,m)):
        degrees={}
        for e in poly.to_dict():degrees[e[2]]=max(e[1],degrees.get(e[2],-1))
        for i in range(count):
            for j,val in degrees.items():weights[offset+i,i+j]=val
    mat=np.full((N,N),-10**7,dtype=int)
    for (i,j),v in weights.items():mat[i,j]=v
    idx,perm=linear_sum_assignment(mat,maximize=True)
    assert list(idx)==list(range(N))
    q=[0]*N
    for _ in range(N):
        for (i,j),v in weights.items():
            q[j]=max(q[j],q[perm[i]]+v-weights[i,perm[i]])
    p=[weights[i,perm[i]]-q[perm[i]] for i in range(N)]
    assert all(p[i]+q[j]>=v for (i,j),v in weights.items())
    return sum(p)+sum(q)


def main():
    polys=rational_plane_polys()
    prime=65521
    G=nmod_mpoly_ctx.get(('s','u'),prime)
    rs=[G.from_dict({(e[1],e[2]):int(c.numerator)*pow(int(c.denominator),-1,prime)%prime
                     for e,c in f.to_dict().items()}) for f in polys]
    assert all(f.degrees()[2]==int(g.degrees()[1]) for f,g in zip(polys,rs))
    results=[rs[0].resultant(r,1) for r in rs[1:]]
    bounds=[resultant_upper(polys[0],f) for f in polys[1:]]
    assert bounds==[658,858,936]
    assert all(r.degrees()==(n,0) for r,n in zip(results,bounds))
    assert results[0].gcd(results[1]).gcd(results[2])==1
    print("B octic and mean recaptured; three eliminants have exact degrees",bounds)
    print("Common gcd mod 65521 is 1. Exceptional 2s+3=0 gives gcd u^8 over the rationals.")


if __name__=='__main__':
    main()
