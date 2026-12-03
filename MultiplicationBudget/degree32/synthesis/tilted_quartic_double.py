"""Tilted pencil: exact degree-two angular terms on the simultaneous strong-shift chart."""
from flint import fmpq_mpoly_ctx
from quartic_scale_jet import coeff,div_monic_z


def main():
    R=fmpq_mpoly_ctx.get(("Z","r","b","a","c","P","Q","W","u","v","p","i","j","g"))
    Z,r,b,a,c,P,Q,W,u,v,p,i,j,g=R.gens()
    zero=R.constant(0)
    A=2*P+a; B=2*Q+c
    k=P-3*a/2; l=Q-3*c/2
    chi=W/3+5*a*c/2+P*B+Q*A-2*P*Q
    d=Z**3+p*Z**2+r*Z+b
    quotient,rem=div_monic_z(R,Z**8,d)
    beta=coeff(R,rem,0,2)
    even=(A+k)*Z**2+i*Z+k*r+u
    odd=(B+l)*Z**2+j*Z+l*r+v
    qe,re=div_monic_z(R,8*P*Z**7-even*quotient,d)
    qo,ro=div_monic_z(R,8*Q*Z**7-odd*quotient,d)
    d7=W/3-a*c/2+2*P*(B+l)+2*Q*(A+k)-6*P*Q
    mix=div_monic_z(R,(W+56*P*Q)*Z**6-(d7*Z+g)*quotient-even*qo-odd*qe,d)[1]-beta*chi
    r6=coeff(R,re,0,1)-A*beta
    r5=coeff(R,ro,0,1)-B*beta
    r10=coeff(R,re,0,2)
    r9=coeff(R,ro,0,2)
    r7=coeff(R,mix,0,1)
    low_zero={x:0 for x in (8,9,10,11,12,13)}
    assert r6.subs(low_zero)==4*a*r**3 and r5.subs(low_zero)==4*c*r**3
    assert coeff(R,mix,0,0).subs({**low_zero,3:0,4:0})==W*r**3/3
    for row,one,angular,slot,shift in ((r6,a,A,i,u),(r5,c,B,j,v)):
        terms=row.subs({2:1}).to_dict()
        # r has its own order. All smaller-degree terms are displayed.
        jets=R.from_dict({m:z for m,z in terms.items() if m[1]+sum(m[8:])<=2})
        assert jets==2*(3*r*angular*p-3*r*slot-2*shift*p)
        assert row.subs(low_zero)==4*one*r**3
    for row,der in ((r10,2*u),(r9,2*v),(r7,2*(B*u+A*v))):
        terms=row.subs({1:0,2:1}).to_dict()
        assert R.from_dict({m:z for m,z in terms.items() if sum(m[8:])<=1})==der
        assert row.subs(low_zero)==zero
    print("Two first-order readouts, a mixed readout, and both cubic corrections agree in the original jet ring.")


if __name__=="__main__":
    main()
