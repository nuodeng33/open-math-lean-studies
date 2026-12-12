"""Two exact finite-free norm calculations at the first monomial head.
The field of the original problem stays in characteristic zero. See reflection-monomial.md.
"""
from flint import fmpq_mpoly_ctx, nmod_mpoly_ctx, fmpq_mat
from reflection_monomial import build, rows, a,b,d,f,g,x,t,u,c

ring = fmpq_mpoly_ctx.get(('H','Z','x','v','t'))
H, Z, X, V, T = ring.gens()
one = ring.constant(1)
prime = 65521
residue = nmod_mpoly_ctx.get(('H','Z'), prime)


def chart(f_zero):
    """Return the high and low equations, removing the indicated power of b."""
    _,C,W,L,P,_,_,_,_,S,R = build()
    r11,r10,r9,r7 = R[:4]
    if f_zero:
        e = rows()
        raw = [S[7], S[6], e[2], e[3], r10.subs({8:0}), e[5]]
        parity = (1,0,0,0,0,0)
    else:
        r9p = r9+2*a*r11
        r7p = r7+2*a*r9p+2*b*r10-C[4]*r11
        J0 = L[3]-3*a*g-3*b*f
        raw = [S[7], S[5], f*S[3]-(L[3]-P[11])*S[6], f*r11+40*a*b*r10,
               r9p.subs({8:0}), f*r7p-J0*r10+f*c*S[7]]
        parity = (1,1,1,1,1,1)

    def convert(p, r):
        base = p.subs({0:1,3:0} if f_zero else {0:1,4:0})
        result = ring.constant(0)
        for (ia,ib,id_,i,j,ix,it,iu,ic),co in base.to_dict().items():
            assert ia == iu == ic == 0
            power = int(ib+j)
            assert power % 2 == r
            result += co*H**(power//2)*(Z-X/2)**id_*V**(i+j)*X**ix*T**it
        return result

    return [convert(p,r) for p,r in zip(raw, parity)]


def fold(p, var, mod, divisor):
    """Use var**2 = mod/divisor. Require exact division in the polynomial ring."""
    while p.degrees()[var] >= 2:
        low, high = {}, {}
        for m,co in p.to_dict().items():
            if m[var] < 2:
                low[m] = co
            else:
                e = list(m)
                e[var] -= 2
                high[tuple(e)] = co
        h = ring.from_dict(high)
        assert not h % divisor
        p = ring.from_dict(low)+(h//divisor)*mod
    return p


def planes(f_zero):
    s7,sv,sh,p11,linear,p7 = chart(f_zero)
    x2 = X**2-s7/10
    assert x2 == 4*H*Z-18*H+12*Z**2-20*Z-ring.constant(6)/5
    scale = H if f_zero else one
    rel = scale*V**2-(3*sv if f_zero else 3*sv/5)
    assert rel.degrees()[3] <= 1
    assert rel.derivative(3)==0 if f_zero else scale==one

    def red(p):
        return fold(fold(p,3,rel,scale),2,x2,one)

    def norm(p):
        # First v, then x. The common root is sufficient even on the branch locus.
        p = red(p)
        w = p.derivative(3)
        z = p-V*w
        n = z*w*rel.derivative(3)-w*w*(rel-V*rel.derivative(3))
        assert not n % scale
        q = red(z*z+n//scale)
        j = q.derivative(2)
        out = (q-X*j)**2-x2*j*j
        assert all(i==0 for i in out.degrees()[2:])
        return out

    assert red(linear).degrees()[4]==1
    assert red(p11).degrees()[4]==red(p7).degrees()[4]==2
    return [norm(sh)] + [norm(red(p).resultant(red(linear),4)) for p in (p11,p7)]


def mod(p):
    return residue.from_dict({m[:2]: int(v.p)*pow(int(v.q),-1,prime)%prime
                              for m,v in p.to_dict().items()})


def defect(p,q,idx,k,at_infinity):
    """Corank of Sylvester multiplication truncated mod y^k, over Q."""
    n,m = [int(z.degrees()[idx]) for z in (p,q)]
    size = n+m
    mat = fmpq_mat(size*k,size*k)
    for pol,cols,start in [(p,m,0),(q,n,m)]:
        top = int(pol.total_degree())
        for ex,co in pol.to_dict().items():
            deg = int(ex[idx])
            order = top-sum(map(int,ex)) if at_infinity else int(ex[1-idx])
            for layer in range(k-order):
                for j in range(cols):
                    mat[(layer+order)*size+deg+j,layer*size+start+j] = co
    return size*k-mat.rank()


def bound(p,q):
    # Column of the transposed Sylvester matrix indexed by the Z power j.
    n,m = [int(z.degrees()[1]) for z in (p,q)]
    weights = [max(j,3*j-44) for j in range(m+n)]
    value = -sum(weights)
    for pol,cols in ((p,m),(q,n)):
        mons = [(int(i),int(j)) for i,j,*_ in pol.to_dict()]
        value += sum(max(3*i+weights[j+s] for i,j in mons) for s in range(cols))
    return value


def check(f_zero):
    p,q,r = planes(f_zero)
    idx = int(f_zero)
    pm,qm,rm = map(mod,(p,q,r))
    for pol,z in zip((p,q,r),(pm,qm,rm)):
        assert z.degrees()==pol.degrees()[:2]
    l1,l2 = [pm.resultant(z,idx) for z in (qm,rm)]
    common = l1.gcd(l2)
    if f_zero:
        assert bound(p,q)==3*896
        assert (l1.degrees()[0],l2.degrees()[0])==(896,968)
        assert common==residue.gens()[0]**24
        assert defect(p,q,1,2,False)==34
        assert defect(p,r,1,3,False)==24
        print('F=0: 896,968; gcd H^24; orders at least 34,24 at H=0')
    else:
        assert [(z.degrees()[0],z.total_degree()) for z in (p,q)]==[(12,20),(28,48)]
        loss = defect(p,q,0,10,True)
        assert loss==28
        assert l1.degrees()[1]==20*28+48*12-12*28-loss==772
        assert l2.degrees()[1]==844 and common==1
        print('G=0: 772,844; gcd 1; degree loss at infinity at least 28')


def both_zero():
    # Normalize a=1 and use the invariant coordinates H=b^2, Z=d+x/2, x=alpha.
    _,_,_,L,P,_,_,_,_,S,_ = build()
    def special(p,r):
        value = ring.constant(0)
        for (ia,ib,id_,i,j,ix,it,iu,ic),co in p.subs({0:1,3:0,4:0,7:0}).to_dict().items():
            assert ia == i == j == it == iu == ic == 0
            assert ib%2==r
            value += co*H**(ib//2)*(Z-X/2)**id_*X**ix
        return value

    s7,s6,s5,j = [special(p,r) for p,r in zip(
        (S[7],S[6],S[5],L[3]-P[11]),(1,0,1,1))]
    assert j == 20*(5-H-6*Z)
    # Polynomial substitution by a scalar polynomial via ring composition.
    z0 = (5-H)/6
    value = sum(co*H**i*z0**j*X**k for (i,j,k,*_),co in s7.to_dict().items())
    assert 3*value == 2*(5*H**2+220*H+15*X**2+143)
    difference = fold(s5-s6,2,X**2-s7/10,one)
    assert difference.degrees()[2] == 0
    proj = difference.resultant(s7.resultant(s5,2),0)
    assert proj.degrees()==(0,16,0,0,0)
    small = nmod_mpoly_ctx.get(('Z',),31)
    image = small.from_dict({(m[1],):int(v.p)*pow(int(v.q),-1,31)%31
                             for m,v in proj.to_dict().items()})
    assert image.degrees()==(16,)
    assert sorted((fac.degrees()[0],e) for fac,e in image.factor()[1])==[(4,1),(12,1)]
    print('F=G=0: norm conic or degree 16, factorization mod 31 of degrees 4+12')


if __name__ == '__main__':
    check(False)
    check(True)
    both_zero()
