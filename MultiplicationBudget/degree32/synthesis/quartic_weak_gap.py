"""The simultaneous-large two-shift obstruction in the q/s -> 0 chart."""
from flint import fmpq_mpoly_ctx
from quartic_scale_jet import coeff, div_monic_z


def main():
    ring=fmpq_mpoly_ctx.get(('s','P','Q','a','b','u','v','W'))
    s,P,Q,a,b,u,v,W=ring.gens();one=ring.constant(1);zero=ring.constant(0)
    A=2*P+a;B=2*Q+b;k=P-3*a/2;l=Q-3*b/2
    chi=W/3+5*a*b/2+P*B+Q*A-2*P*Q
    Cr=[one,zero,A,B,s,chi,(A-k-2*u/3)*s,(B-l-2*v/3)*s]+[zero]*10
    Yr=[one,zero,8*P,8*Q,zero,W+56*P*Q]+[zero]*12
    ratio=[];root=[one]
    for n in range(18):
        ratio.append(Yr[n]-sum((ratio[k]*Cr[n-k] for k in range(n)),zero))
        if n:root.append((ratio[n]-sum((root[k]*root[n-k] for k in range(1,n)),zero))/2)
    assert coeff(ring,root[14],0,3)==-5*a/4+5*u/8
    assert coeff(ring,root[15],0,3)==-5*b/4+5*v/8
    phi=coeff(ring,root[17]+k*root[15]+l*root[14],0,3)
    assert phi==25*a*b/4-5*u*v/6+5*W/24
    assert phi.compose(s,P,Q,a,b,u,v,8*u*v/3-30*a*b)==-5*u*v/18

    ring=fmpq_mpoly_ctx.get(('z','p','r','b','A','k','j','middle'))
    z,p,r,b,A,k,j,middle=ring.gens();d=z**3+p*z*z+r*z+b
    q,rem=div_monic_z(ring,z**8,d)
    h=div_monic_z(ring,(3*A+2*k)*z**7-((A+k)*z*z+middle*z+r*k+j)*q,d)[1]
    n=coeff(ring,h,0,2)
    assert n.subs({1:0,7:0})==2*b*j
    centre={1:0,2:0,6:0,7:0}
    assert [n.derivative(i).subs(centre) for i in (1,7,6)]==[0,0,2*b]
    mix=div_monic_z(ring,z**6-z*q/3,d)[1]-coeff(ring,rem,0,2)/3
    assert mix.subs({1:0})==r**3/3
    print('Native weak-q high gap, suppressed odd slopes, and mixed cubic obstruction verified.')


if __name__=='__main__':main()
