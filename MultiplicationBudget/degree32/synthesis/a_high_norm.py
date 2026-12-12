"""Exact checks for the A norm over the high S field, in characteristic zero."""
import sympy as sy

from a_uniform_axis import V, U, W, A, B, p, q, rho, o, t, oriented
from a_linear_head import G1
from a_linear_endpoint import endpoint


def pole_row(ii):
    # alpha=K, epsilon=1, delta=K, G=K*rho; slot 0 now records 1/K.
    pp=oriented(ii)
    dp=1 if ii<=3 else 2
    d0={}
    for mm,cc in pp.to_dict().items():
        d=dp-mm[4]-mm[35]+sum(mm[22:35])
        assert d>=0
        key=(d,*mm[1:4],0,*mm[5:35],0,*mm[36:39],mm[4],0)
        d0[key]=d0.get(key,0)+cc
    return V.from_dict(d0)


def direct():
    rows=[pole_row(ii) for ii in range(8)]
    assert rows[0].subs({0:0})==-t/4
    assert [x.degrees()[39] for x in rows]==[0,1,1,1,2,2,2,2]
    h=[x.subs({0:0,36:0}) for x in rows]
    b0=-h[3].derivative(39)
    d0=q*h[1]-p*h[2]-(2*rho-1)*(U*q-W*p)
    assert not any(z.derivative(j) for z in (b0,d0) for j in (1,2,3,39))
    assert b0.derivative(14)==1 and not d0.derivative(14)
    assert d0.derivative(17)==-q/4
    assert all(k in (5,6,14,16,17,19,37,38) or d<=0
               for z in (b0,d0) for k,d in enumerate(z.degrees()))
    assert h[6]-A*h[5]==p*(U*q/16-b0*rho*(rho-o/4))
    assert h[7]+B*h[5]==q*(W*p/16-b0*rho*(rho-o/4))
    assert h[3]-q*h[1]-p*h[2]==(o/4-rho)*b0+(o/4-2*rho)*(U*q+W*p)
    assert h[4]==(rho**2-rho+o/8)*(U*q+b0/2)+(-rho**2-rho/2+o/8)*W*p
    assert rows[1].derivative(39)==2*U and rows[2].derivative(39)==2*W
    assert rows[5].derivative(39).derivative(39)==-4*(U*q-W*p)
    assert h[5].derivative(39).subs({39:0})==(U*q-W*p)/2
    print("Direct polar identities and both independent S pivots verified.")


def linear():
    u0=(2+sy.I)/5
    r0=sy.simplify(3*u0+4+1/u0)

    def at(pp):
        return sy.expand(sum(sy.Rational(str(cc))*u0**mm[1]*r0**mm[34]
                             for mm,cc in pp.to_dict().items()
                             if sum(mm)==mm[1]+mm[34]))
    assert all(at(pp)==0 for pp in G1)
    idx=[1,34,2,3,6,4,33]
    jac=sy.Matrix([[at(pp.derivative(j)) for j in idx] for pp in G1[:7]])
    assert sy.expand(jac.det())==(19601187968-28922250176*sy.I)/1953125
    for pp in endpoint():
        assert all(k in (3,6,*range(10,22)) or d<=0
                   for k,d in enumerate(pp.subs({34:0}).degrees()))
    print("Nonreal quadratic heads: nonsingular 7 by 7 minor; endpoint at r=0 verified.")


if __name__=="__main__":
    direct()
    linear()
