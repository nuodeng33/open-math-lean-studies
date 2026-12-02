"""Native remainders, independently signed mixed slots, and the degree-nine chart."""
from functools import reduce
from itertools import combinations
from flint import fmpq_mpoly_ctx
from quartic_scale_jet import coeff,determinant,div_monic_z
from quartic_sextic_radius import division


def mixed():
    ctx=fmpq_mpoly_ctx.get(('z','r','b','a','h','P','Q','W','u','v','p','i','j','g'))
    z,r,b,a,h,P,Q,W,u,v,p,i,j,g=ctx.gens();one=ctx.constant(1)
    d=z**3+p*z**2+r*z+b;q,rem=div_monic_z(ctx,z**8,d);beta=coeff(ctx,rem,0,2)
    A=2*P+a;B=2*Q+h;k=P-3*a/2;l=Q-3*h/2
    chi=W/3+5*a*h/2+P*B+Q*A-2*P*Q
    D10=A+k;D9=B+l;D7=W/3-a*h/2+2*P*D9+2*Q*D10-6*P*Q
    de=D10*z*z+i*z+k*r+u;do=D9*z*z+j*z+l*r+v
    qe,re=div_monic_z(ctx,8*P*z**7-de*q,d);qo,ro=div_monic_z(ctx,8*Q*z**7-do*q,d)
    both=div_monic_z(ctx,(W+56*P*Q)*z**6-(D7*z+g)*q-de*qo-do*qe,d)[1]-beta*chi
    rows=[coeff(ctx,re,0,1)-A*beta,coeff(ctx,ro,0,1)-B*beta,coeff(ctx,ro,0,2)]+[coeff(ctx,both,0,n) for n in range(3)]
    small={10:0,11:0,12:0,13:0};data=[h.subs(small) for h in rows]
    assert data[:3]==[r*r*(4*r*a-3*u),r*r*(4*r*h-3*v),2*b*v]
    assert data[4:]==[2*b*(A*v+B*u),2*u*v]
    assert data[3].compose(z,r,b,0*one,h,P,Q,W,0*one,4*r*h/3,p,i,j,g)==W*r**3/3
    assert data[3].compose(z,r,b,a,0*one,P,Q,W,4*r*a/3,0*one,p,i,j,g)==W*r**3/3
    centre={**small,1:0,8:0,9:0}
    assert all(not rows[n].derivative(k).subs(centre) for n in (2,4) for k in range(10,14))
    print('First odd/even/mixed axes and the two vanishing radial derivatives verified.')


def nonic():
    ctx=fmpq_mpoly_ctx.get(('p','r','i','b','V','B','l','j'))
    p,r,i,b,V,B,l,j=ctx.gens();zero=ctx.constant(0);one=ctx.constant(1)
    ds={4:p,2:r,1:i,0:b};q,re=division([zero]*16+[one],ds,6)
    odd=[zero]*15
    for k,x in enumerate(q):
        for n,y in ((4,B+l),(2,V),(0,l*r+j)):odd[k+n]-=x*y
    odd[14]+=3*B+2*l;_,rows=division(odd,ds,6);rows[2]-=B*re[4]
    assert re[3]==-i*(p**4-6*p*p*r+4*p*b+3*r*r)
    assert [h.subs({0:0,1:0,4:0}) for h in rows[1:]]==[zero,zero,2*B*b*i,2*b*j-i*i*l,2*i*j]
    b0=(-one+6*r-3*r*r)/4
    def normalized(h):return h.compose(one,r,i,b0,B-2*V/3,B,l,j)
    reduced=[]
    for n in range(1,6):
        h=normalized(rows[n]);h=h/i if n%2 else h
        out={}
        for e,w in h.to_dict().items():
            k=list(e);assert k[2]%2==0;k[2]//=2;out[tuple(k)]=w
        reduced.append(ctx.from_dict(out))
    matrix=[[h.derivative(k) for k in (5,6,4,7)] for h in reduced]
    assert all(sum((w*y for w,y in zip(row,(B,l,V,j))),zero)==h for row,h in zip(matrix,reduced))
    minors=[determinant([matrix[i] for i in choice]) for choice in combinations(range(5),4)]
    gcd=lambda rows:reduce(lambda a,b:a.gcd(b),rows)
    common=gcd(a.resultant(b,2) for a,b in combinations(minors,2))
    quad=3*r*r+6*r-7
    ninth=126*r**9-801*r**8+3816*r**7-12342*r**6+23784*r**5-28344*r**4+22704*r**3-13234*r*r+5618*r-1231
    assert (common/(quad*ninth)).is_constant() and len(common.factor()[1])==2
    assert (gcd(m.subs({2:0}) for m in minors)/quad).is_constant()
    linear=next(m for m in minors if m.degrees()[2]==1)
    assert all(w.gcd(ninth).is_constant() for w in (linear.derivative(2),linear.subs({2:0})))
    assert normalized(re[5])==-i*quad/2
    print('Normalized even axis: rational resultant gcd is irreducible quadratic times irreducible nonic.')
    return ctx,matrix,minors,ninth


if __name__=='__main__':mixed();nonic()
