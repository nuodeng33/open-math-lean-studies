"""The second, third and fifth moment on the two-sided quartic leading face."""
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring
from flint import nmod_poly


def moments(theta_terms,z_terms,trace):
    L=trace(z_terms)
    theta=trace(theta_terms)
    a=(1-2*L)/(1+2*theta)
    u=(1-a)/2
    return L,theta,a,u


def pair():
    F,r=field("r",QQ)
    v=sum(r**i for i in range(7))
    ts=[v/(v-7*z) for z in (1,r**6)]
    zs=[(1-z)/7 for z in ts]
    L,theta,a,u=moments(ts,zs,sum)
    strength=[z+a*t for z,t in zip(zs,ts)]
    cross=sum(x*x*(1-42*z)+12*z*x for x,z in zip(strength,zs))
    den=2-6*L-2*theta
    num=1+3*a*a+theta*(15*a*a-6*a-1)-6*cross+6*u*u
    assert num.numer.gcd(den.numer).degree()==0
    h=num/den
    assert h.numer.degree()==h.denom.degree()==30
    for p in (h.numer,h.denom):
        assert all(p.get((j,),0)==p.get((30-j,),0) for j in range(31))
    print("Two quartets: coprime numerator and denominator of degree 30 in the ordered ratio, symmetric under inversion.")


def triple():
    K,t=field("t",QQ)
    R,z=ring("z",K)
    v=(3*t*t-4*t+1)/(2*t-3)
    M=z**3+z*z+t*z+v
    rem=(z**7).rem(M)
    c=-rem.get((1,),K.zero)
    d=-rem.get((0,),K.zero)
    assert not rem.get((2,),K.zero)
    slope=7*z**6+c
    inv,_,unit=slope.gcdex(M)
    assert unit==R.one
    ts=(c*inv).rem(M)
    zs=(z**6*inv).rem(M)
    trace=lambda y:3*y.get((0,),K.zero)-y.get((1,),K.zero)+(1-2*t)*y.get((2,),K.zero)
    L,theta,a,u=moments(ts,zs,trace)
    X=zs+a*ts
    cross=trace((X*X*(1-42*zs)+12*zs*X).rem(M))
    assert a==K.one/7
    h=(1+3*a*a+theta*(15*a*a-6*a-1)-6*cross+6*u*u)/(2-6*L-2*theta)
    assert h==5*K.one/7
    p=t.numer
    sextic=12*p**6-48*p**5+95*p**4-104*p**3+78*p**2-36*p+7
    exceptional=(1+2*theta).numer
    want=(2*p-3)*(2*p-1)*(p*p-p+1)*sextic
    assert not want.rem(exceptional) and not exceptional.rem(want)
    assert sum(co*QQ(1,2)**e[0] for e,co in d.numer.items())==0
    mod=nmod_poly([7,-36,78,-104,95,-48,12],13)
    assert [(f.degree(),n) for f,n in mod.factor()[1]]==[(6,1)]
    print("Three quartets: h=5/7 off the pivot. After the two invalid linear roots, only irreducible even degrees 2 and 6 remain.")


if __name__=="__main__":
    pair()
    triple()
