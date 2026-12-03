"""Generic fixed-x horizontal D1 Newton supports, with every target constant symbolic."""
from flint import fmpq_mpoly_ctx
from residue_upper import certified_hull
from itertools import combinations
from math import factorial


def universal_rows(with_last=False, free_residues=False, slope=0):
    stop=18 if with_last else 17
    names=["u","v","s","t","g","A","B","k","l"]+[f"P{i}" for i in range(4,stop) if i!=5]
    ring=fmpq_mpoly_ctx.get(tuple(names))
    u,v,s,t,g,A,B,k,l,*pars=ring.gens()
    return native_rows(ring,(u,v,s,t,g),(A,B,k,l),pars,with_last,free_residues,slope)


def native_rows(ring, variables, heads, pars, with_last=False, free_residues=False, slope=0):
    """Construct the same section over either symbolic or specialized exact coefficients."""
    stop=18 if with_last else 17
    u,v,s,t,g=variables
    A,B,k,l=heads
    zero,one=ring.constant(0),ring.constant(1)
    chi=A*l+B*k-2*k*l
    Y=dict(zip([i for i in range(4,stop) if i!=5],pars))
    D,E=A+k,B+l
    Y.update({0:one,1:zero,2:A+2*D,3:B+2*E,
              5:3*chi+4*A*E+4*B*D-4*A*B+2*D*E})
    def series(c2,c1,jmax):
        c={2:A,3:B,4:s,5:chi,6:c2,7:c1}
        inv=[one]; W=[one];T=[one]
        for j in range(1,jmax+1):
            inv.append(Y[j]-sum((a*inv[j-i] for i,a in c.items() if i<=j),zero))
            W.append((inv[j]-sum((W[i]*W[j-i] for i in range(1,j)),zero))/2)
            if j<=9:T.append(W[j]-sum((a*T[j-i] for i,a in c.items() if i<=j),zero))
        return W,T
    W0,T0=series(zero,zero,7)
    c2=(T0[6]-u)*2/3;c1=(T0[7]-v)*2/3
    W,T=series(c2,c1,17 if with_last else 15)
    assert (T[6],T[7])==(u,v)
    n=T[9]+(A-k)*v+(B-l)*u
    assert n.degrees()[:5]==(0,0,0,0,0)
    if free_residues:
        # Use two alternative independent frozen constants n and b0.
        # Their respective slopes in the original target are both 1/2.
        nvar,bvar=Y[9],Y[13]
        Y[9]+=2*(nvar-n)
        W,T=series(c2,c1,13)
        base=(W[13]+nvar*s/2-u*v/3)
        assert base.degrees()[:5]==(0,0,0,0,0)
        Y[13]+=2*(bvar-base)
        W,T=series(c2,c1,17 if with_last else 15)
        n=T[9]+(A-k)*v+(B-l)*u
        assert n==nvar and W[13]==bvar+u*v/3-n*s/2
    qn=W[13]
    beam=B+slope*A
    c=[zero,c1,c2,chi,s,B,A,zero,one]
    G=[g,B-l,A-k,zero,one]
    d=[a*beam for a in W[:13][::-1]]
    d[2]+=qn;d[1]+=slope*qn;d[0]-=A*qn
    def mul(a,b):
        f=[zero]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): f[i+j]+=x*y
        return f
    def div(a,b):
        f=a[:];out=[zero]*(len(a)-len(b)+1)
        for j in reversed(range(len(out))):
            out[j]=f[j+len(b)-1]
            for i,x in enumerate(b): f[i+j]-=out[j]*x
        return out,f[:len(b)-1]
    f=mul(G,d);f[10]+=n;f[9]+=slope*n
    qq,r=div(f,c)
    vnum=[(qq[i]-c[i]*beam)*n-2*qn*beam*G[i] for i in range(5)]
    cst=2*qn*vnum[4]
    vnum=[a*n for a in vnum];vnum[0]-=cst
    _,rem=div(mul(G,vnum),c)
    lo=[r[i]*n**3-2*qn*rem[i] for i in (6,5,3)]
    hi=[beam*(W[14]-t*u/2)+qn*(A*A-s-slope*B),
        beam*(W[15]-t*v/2)+qn*(2*A*B-chi+slope*(A*A-s))]
    if with_last:
        lo.append(beam*(W[17]-t*T[9]/2)+qn*(2*A*chi+2*B*s-3*A*A*B-c1+slope*(2*A*s+B*B-A**3-c2)))
    return ring,hi+lo


def main(slope=0):
    _,rows=universal_rows(slope=slope)
    ss=[sorted({tuple(map(int,k[:5])) for k in f.to_dict()}) for f in rows]
    vols=[];h={};mv=0
    for count in range(1,6):
        for ids in combinations(range(5),count):
            p=ss[ids[0]] if count==1 else [
                tuple(x+y for x,y in zip(a,b)) for a in h[ids[:-1]] for b in h[ids[-1],]]
            h[ids],v=certified_hull(p,True);vols.append(v);mv+=(-1)**(5-count)*v
    print("horizontal supports",list(map(len,ss)),"normalized volume sum",mv)
    assert mv==45*factorial(5)

if __name__=="__main__":main()
