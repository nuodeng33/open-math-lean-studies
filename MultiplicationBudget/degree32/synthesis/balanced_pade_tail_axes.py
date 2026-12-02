"""Finite simple-tail obstructions at the balanced monomial B centre."""
from flint import nmod_mpoly_ctx
from balanced_pade_boundary import rational_plane_polys,resultant_upper


def main():
    prime=65521
    G=nmod_mpoly_ctx.get(('s','u'),prime)
    s,_=G.gens()
    sign_conic=s*s+3*s+59787
    assert pow(9-4*59787,(prime-1)//2,prime)==prime-1
    for tail,degrees,expected in [
        ('constant_s',[636,820,894],G.constant(1)),
        ('linear_u',[658,1456],sign_conic),
        ('quadratic_u',[658,1456],sign_conic),
        ('degree_two_u',[636,2748],sign_conic),
    ]:
        p=rational_plane_polys(tail)
        ps=[G.from_dict({(e[1],e[2]):int(c.numerator)*pow(int(c.denominator),-1,prime)%prime
                          for e,c in f.to_dict().items()}) for f in p]
        assert all(f.degrees()[2]==g.degrees()[1] for f,g in zip(p,ps))
        elim=[ps[0].resultant(g,1) for g in ps[1:]]
        assert [resultant_upper(p[0],g) for g in p[1:]]==degrees
        assert [f.degrees() for f in elim]==[(d,0) for d in degrees]
        g=elim[0]
        for f in elim[1:]:
            g=g.gcd(f)
        assert g==expected
        print(tail,"degrees",degrees,"gcd modulo 65521",g)


if __name__=='__main__':
    main()
