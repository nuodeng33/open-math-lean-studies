"""Nonunit Q: a unit coefficient at the J*r=2 node on the far chart."""
from flint import fmpz_mpoly_ctx, nmod_mpoly_ctx
from even_axis_binary_neighbours import native_system


def blowup_rows():
    # At the normalized t=-10 slice J*r=2, T=a^4/(a+1+d*r).
    # All seven new quantities after retaining a,b,J and r are integral.
    _,_,native,_=native_system(1)
    Z=fmpz_mpoly_ctx.get(("J","c","B","a","d","q","l","h","s","k","r"))
    J,c,B,a,d,q,l,h,s,k,r=Z.gens()
    values=[J,2*c,B,a,r,q*r-1,l,2*h,r*s,2*k]
    denominator=a+1+d*r
    out=[]
    for p in native:
        tdegree,ldegree=int(p.degrees()[4]),int(p.degrees()[6])
        f=Z.constant(0)
        for mon,co in p.to_dict().items():
            term=Z.constant(int(co))*denominator**(tdegree-mon[4])
            term*=a**(4*mon[4])*(a*a+2*l*B)**mon[6]*B**(ldegree-mon[6])
            for i in (0,1,2,3,5,7,8,9):
                term*=values[i]**mon[i]
            f+=term
        # Replace each exact integer factor 2 by J*r, then extract the
        # maximal componentwise common J- and r-powers before reducing.
        dd={}
        for mon,co in f.to_dict().items():
            n=int(co);power=abs(n)&-abs(n);v=power.bit_length()-1
            m=list(mon);m[0]+=v;m[10]+=v
            dd[tuple(m)]=dd.get(tuple(m),0)+n//power
        dd={m:v for m,v in dd.items() if v}
        j_min=min(m[0] for m in dd)
        r_min=min(m[10] for m in dd)
        out.append(Z.from_dict({(m[0]-j_min,)+m[1:10]+(m[10]-r_min,):v for m,v in dd.items()}))
    return Z,out


def main():
    Z,rows=blowup_rows()
    F=nmod_mpoly_ctx.get(Z.names(),2)
    J,c,B,a,d,q,l,h,s,k,r=X=F.gens()
    ff=[F.from_dict({m:int(n)%2 for m,n in f.to_dict().items()}) for f in rows]
    # Check both full closed axes before specializing J,r to their common origin.
    at_r=[f.subs({10:0}) for f in ff]
    assert at_r[3]==a**4*(B*h+a**3)
    assert at_r[4]==a**4*(B*q+B*h+a**3)
    assert at_r[5]==a*a*(J*J*(a+1)+c*a**4+B*a**5+a**6+a**5)
    # Clear B in the substitution h=a^3/B, c=a(B+a+1)+J^2(a+1)/a^4.
    def on_axis(f,r_zero):
        values=[J,c,B,a,d,q,l,h,s,k,r]
        values[10 if r_zero else 0]=F.constant(0)
        values[5]=F.constant(0)
        values[1]=a*(B+a+1)*a**4+(J**2*(a+1) if r_zero else 0)
        values[7]=a**3
        highest_c=int(f.degrees()[1]);highest_h=int(f.degrees()[7])
        result=F.constant(0)
        for m,co in f.to_dict().items():
            term=F.constant(int(co))*a**(4*(highest_c-m[1]))*B**(highest_h-m[7])
            for i,exp in enumerate(m):
                if exp:term*=values[i]**exp
            result+=term
        return result
    for axis in (False,True):
        for i in (3,4,5):
            assert not on_axis(ff[i],axis)
    assert not on_axis(ff[6],False)
    assert not on_axis(ff[6]-a**6*J,True)
    at_j=[f.subs({0:0}) for f in ff]
    assert at_j[3]+at_j[4]==a**4*B*q*(1+(B+1)*a*r)
    jac=[ff[i].subs({0:0,10:0}) for i in (3,4,5)]
    assert jac[0].derivative(7)==a**4*B and jac[0].derivative(5)==0
    assert jac[1].derivative(5)==a**4*B and jac[2].derivative(1)==a**6
    assert not jac[0].derivative(1) and not jac[1].derivative(1)
    print("On J=0 the sixth row vanishes identically; on r=0 it is a^6*J.")
    print("Three unit pivots imply that R6/J is a unit at the common node.")


if __name__=="__main__":
    main()
