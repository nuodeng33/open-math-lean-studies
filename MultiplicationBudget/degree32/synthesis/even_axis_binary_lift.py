"""First Witt-level constraints at the smooth translated binary component."""
from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx
from even_axis_native import build


def true_rows(w=(-5,-4,-3,-2,-6,2,-3,-5,-2,-4)):
    R,fs=build(None);x=list(R.gens());x[11]=fs[6].subs({11:0});x[7]=fs[7].compose(*x).subs({7:0})/2
    cols=[0,1,2,3,4,5,6,8,9,10]
    ring=fmpz_mpoly_ctx.get(("v","c","b","a","t","E","l","g","S","K"))
    Z=ring.gens()
    out=[]
    for index in (0,8,1,2,3,4,5,9,10,11):
        terms={tuple(int(k[i]) for i in cols):v for k,v in fs[index].compose(*x).to_dict().items()}
        def valuation(z):
            def val(a):return (a&-a).bit_length()-1
            return val(abs(int(z.numerator)))-val(abs(int(z.denominator)))
        orders=[valuation(z)+sum(i*j for i,j in zip(m,w)) for m,z in terms.items()]
        order=min(orders)
        curve={}
        for (m,z),n in zip(terms.items(),orders):
            # All coefficients are dyadics before normalization.
            a=int(z.numerator);d=int(z.denominator)
            assert d&(d-1)==0
            power=abs(a)&-abs(a)
            curve[m]=(a//power)*(2**(n-order))
        out.append(ring.from_dict(curve))
    return ring,out


def first():
    ring,fs=true_rows()
    v,c,b,a,t,e,l,g,s,k=Z=ring.gens()
    F=nmod_mpoly_ctx.get(ring.names(),2)
    def red(f):return F.from_dict({m:int(n)%2 for m,n in f.to_dict().items()})
    x=list(Z);x[2]=ring.constant(1);x[0]=c+a+1;x[6]=1+e;x[7]=(1+e)*(c+a+1)
    out=[]
    for i,f in enumerate(fs):
        f0=f.compose(*x)
        assert all(int(v)%2==0 for v in f0.to_dict().values())
        corr=red(f0//2)
        jac=[red(f.derivative(j).compose(*x)) for j in (2,0,6,7)]
        out.append((corr,jac))
    return F,out


def determinant(m):
    from itertools import permutations
    ret=m[0][0].context().constant(0)
    for perm in permutations(range(len(m))):
        t=1
        for j,k in enumerate(perm):
            t*=m[j][k]
        ret+=t  # characteristic two
    return ret


def main():
    ring,fs=true_rows()
    v,c,b,a,t,e,l,g,s,k=Z=ring.gens()
    F=nmod_mpoly_ctx.get(ring.names(),2)
    def divided(f,j):
        assert all(int(a)%(2**j)==0 for a in f.to_dict().values())
        return F.from_dict({m:int(co//(2**j))%2 for m,co in f.to_dict().items()})
    xx=list(Z)
    xx[2]=1+2*b;xx[0]=c+a+1+2*v;xx[6]=1+e+2*l;xx[7]=(1+e)*(c+a+1)+2*g
    rows=[]
    for i,f in enumerate(fs):
        lift=divided(f.compose(*xx),2 if i in (2,4) else 1)
        assert all(sum(m[j] for j in (2,0,6,7))<=1 for m in lift.to_dict())
        rows.append([lift.derivative(j) for j in (2,0,6,7)]+[lift.subs({2:0,0:0,6:0,7:0})])
    V,C,B,A,T,E,L,G,S,K=F.gens()
    P=C+A*A+A+1;alpha=E+1;ids=[0,3,5,6]
    # These four are among the rows divided only once.
    assert determinant([rows[i][:4] for i in ids])==alpha*P**8
    def comp(i):
        h=determinant([rows[j] for j in ids+[i]])
        for unit in (P,alpha):
            while h and not h%unit:
                h//=unit
        return h
    assert comp(2)==(P+1)*(P*P+P+1)
    assert comp(9)==A*A+A*S+A+S*S+K
    assert comp(7)==E*S+S*S+S+1
    sub=list(F.gens());sub[1]=A*A+A;sub[9]=A*A+A*S+A+S*S
    r1,r4=[comp(i).compose(*sub) for i in (1,4)]
    assert r1.derivative(4)*r4+r4.derivative(4)*r1==E+S*S
    assert (E+S*S).resultant(comp(7),5)==(S+1)**3

    # On P=0 and U nonzero the seventh row first gives b=1 mod 2.
    xx=list(Z);xx[2]=ring.constant(1)
    reduced=divided(fs[2].compose(*xx),1)
    xx=list(F.gens());xx[1]=A*A+A+1;xx[0]=A*A
    assert reduced.compose(*xx)==L+E+1

    # At e_local=1 all four small differences are multiples of 2.
    xx=list(Z);xx[2]=1+2*b;xx[1]=a*a+a+1+2*c;xx[0]=a*a+2*v
    xx[6]=1+e+2*l;xx[7]=(1+e)*a*a+g
    assert divided(fs[4].compose(*xx),1)==G
    assert divided(fs[6].compose(*xx),1)==(A**4+A*A)*G+E+1
    # A stronger constraint on an odd ramification index follows directly
    # from the squared b-shift in the true fourth odd row.
    sub=list(F.gens());sub[2]=F.constant(1);sub[1]=A*A+A+1;sub[0]=A*A;sub[6]=E+1
    rb=(F.gens()[2]+1)
    unit4=divided(fs[4],0)//(rb*rb)
    assert unit4.compose(*sub)==G+(E+1)*A*A
    xx=list(Z);xx[2]=ring.constant(1)
    assert divided(fs[4].compose(*xx),1).compose(*sub)==G+(E+1)*A*A
    # If G+(E+1)A² is a unit, the first two summands have orders
    # 2*v(b-1) and v(2), unequal in an odd-index value group.

    B=b-1;al=1+e
    rel=fs[2]-B*fs[7]-al*B**3
    assert all(int(n)%2==0 for n in rel.to_dict().values())
    sub[7]=(E+1)*A*A
    assert not divided(rel,1).compose(*sub)

    xx=list(Z);xx[2]=1+b;xx[1]=a*a+a+1+c;xx[0]=a*a+c+v
    xx[6]=1+e+l;xx[7]=(1+e)*(a*a+c)+g
    def initial(f,weights):
        # Work in the ramified chart pi^3=2, with integral angular variables.
        orders={}
        for m,n in f.to_dict().items():
            z=int(n);valuation=(abs(z)&-abs(z)).bit_length()-1
            orders[m]=sum(int(i)*j for i,j in zip(m,weights))+3*valuation
        n=min(orders.values())
        return n,F.from_dict({m:1 for m,v in orders.items() if v==n})
    w=[1,1,2,0,0,0,1,1,0,0]
    assert initial(fs[0].compose(*xx),w)==(2,V**2)
    w[0]=2
    coeff=[initial(fs[i].compose(*xx),w) for i in (0,3,5,6)]
    assert all(i==3 for i,_ in coeff)
    assert coeff[3][1]+coeff[2][1]+coeff[1][1]+(E+1)*coeff[0][1]==E+1
    # Keep all five small deviations formal. The valuation argument uses
    # only these exact polynomial congruences and their constant terms.
    V,C,B,A,T,E,L,G,S,K=F.gens()
    pol=[f.compose(*xx) for f in fs]
    head=[divided(f,0) for f in pol]
    b0={2:0};origin={0:0,1:0,2:0,6:0,7:0}
    assert head[7]==B*L
    assert head[0].subs(b0)==V*(V+C*C)
    assert head[0].derivative(2).subs(b0)==V*V+(A+1)*C*C
    assert head[3].subs(b0)==(E+1)*V*V+L*C*C and not head[3].derivative(2).subs(b0)
    assert divided(pol[3].subs(origin),1)==F.constant(0)
    assert head[4]==B**2*((E+1)*(V+B*A)+A*L+G)
    # Integer remainder of row 2 after choosing this monomial lift.
    row2=divided(pol[2]-b*b*((e+1)*b+l),1)
    assert row2==B*(E+1)+L + V*B*(E+1)+V*(A+1)*L+V*G+C*B*L+B*B*(A+1)*(E+1)+B*(A*A+A+1)*L+B*A*G
    row4=divided(pol[4]-b*b*((e+1)*(v+b*a)+a*l+g),1)
    assert not row4.subs({0:0,2:0,6:0,7:0}) and row4.derivative(7).subs(origin)==1
    comb=pol[6]+pol[5]+pol[3]+(e+1)*pol[0]-(e+1)*(v*v+b*c*c)
    assert not divided(comb,0)%(B*B)
    assert divided(comb.subs(origin),1)==E+1
    print("The entire weight-1666 position excludes any extension with both ramification index and residue degree odd.")



if __name__=="__main__":
    main()
