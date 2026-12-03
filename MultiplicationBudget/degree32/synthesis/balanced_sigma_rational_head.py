"""Tangent cone of the remaining rational high centre, computed over Q."""
from collections import defaultdict

from flint import fmpq, fmpq_mat, fmpq_mpoly_ctx, fmpq_poly

from balanced_sigma_corner import infinity_chart
from balanced_sigma_general_projection import projections


def tangent(high):
    quadratic,cubic,necessary=[infinity_chart(h,True) for h in high]
    r=fmpq_mpoly_ctx.get(("t","r"))
    t,R=r.gens()
    zero=r.constant(0)
    u0=fmpq(5,8)

    def value(h,S,T,precision):
        """Set Q=t, U=5/8+tR, using ord(S)>=1, ord(T)>=2."""
        cut=t**precision
        terms=defaultdict(dict)
        for (iq,is_,iu,it,a,x),c in h.to_dict().items():
            assert not a and not x
            if iq+is_+2*it<precision:
                terms[it,is_,iq][iu]=c
        grouped=defaultdict(lambda:zero)
        for (it,is_,iq),co in terms.items():
            p=fmpq_poly([co.get(j,0) for j in range(max(co)+1)])
            shifted=p(fmpq_poly([u0,1]))
            poly=r.from_dict({(j,j):v for j,v in enumerate(shifted.coeffs()) if j<precision and v})
            grouped[it,is_]+=poly*t**iq
        acc=zero
        for it in reversed(range(max((k[0] for k in grouped),default=0)+1)):
            part=zero
            for js in reversed(range(max((k[1] for k in grouped if k[0]==it),default=0)+1)):
                part=(part*S+grouped[it,js])%cut
            acc=(acc*T+part)%cut
        return acc

    base={0:0,1:0,2:u0,3:0}
    def cval(h):
        return h.subs(base).to_dict().get((0,0,0,0,0,0),fmpq(0))
    equations=(quadratic,cubic)
    jac=fmpq_mat([[cval(g.derivative(i)) for i in (1,3)] for g in equations])
    norm=jac.det()
    assert int(norm.numerator)%8101 and int(norm.denominator)%8101
    inverse=jac.inv()
    S=T=zero
    for k in range(1,42):
        a,b=(value(g,S,T,k+1) for g in equations)
        S-=inverse[0,0]*a+inverse[0,1]*b
        T-=inverse[1,0]*a+inverse[1,1]*b
        assert all(d[0]>=2 for d in T.to_dict())
    assert all(not value(g,S,T,42) for g in equations)
    residual=value(necessary,S,T,42)
    assert {d[0] for d in residual.to_dict()}=={41}
    p=fmpq_poly([residual.to_dict().get((41,i),0) for i in range(42)])
    x=fmpq_poly([0,1])
    expected=x**3*(716*x**2+405)**19
    c=p.leading_coefficient()/expected.leading_coefficient()
    assert p==c*expected and int(c.numerator)%8101 and int(c.denominator)%8101
    assert T.to_dict()[2,0]==fmpq(240,407) and T.to_dict()[2,2]==fmpq(11456,10989)
    print("The rational tangent cone is a unit times n^3*(716*n^2+405*Q^2)^19.")


if __name__=="__main__":
    _,e,h,f=projections(None,element=True)
    tangent((e,h,f))
