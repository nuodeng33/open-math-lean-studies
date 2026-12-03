"""Adjacent binary chart B in the maximal ideal and C a unit.

Recover L with the actual slope D=3B+2.  Two different pivots for K
control divisibility by 2, then give a contradiction with no residue guards.
"""
from flint import nmod_mpoly_ctx
from even_axis_binary_neighbours import native_system
from even_axis_weight_64 import Laurent


def coefficient(p, column, value):
    return p.context().from_dict({
        tuple(n if i != column else 0 for i, n in enumerate(m)): c
        for m, c in p.to_dict().items() if m[column] == value
    })


def primitive_at_two(p):
    if not p:
        return p
    content = abs(int(p.content()))
    return p // (content & -content)


def check():
    Z, _, equations, _ = native_system(0)
    J,C,B,a,T,E,L,H,S,K = Z.gens()
    D = 3*B+2
    assert equations[7].derivative(6) == D and equations[1].derivative(9) == -D
    l_numerator = -equations[7].subs({6:0})
    k_numerator = equations[1].subs({9:0})
    residue = nmod_mpoly_ctx.get(Z.names(), 2)
    j,c,b,aa,t,e,l,h,s,k = residue.gens()

    def mod_two(p, divisor=1):
        assert all(int(v)%divisor==0 for v in p.to_dict().values())
        return residue.from_dict({m:(int(v)//divisor)%2 for m,v in p.to_dict().items()})

    assert mod_two(l_numerator).subs({2:0}) == aa**2

    def clear_l_and_h(p):
        degree = max(m[6]+m[7] for m in p.to_dict())
        out = Z.constant(0)
        for m,v in p.to_dict().items():
            n_l,n_h=m[6],m[7]
            mon=list(m)
            mon[6]=0
            out += Z.from_dict({tuple(mon):v})*D**(degree-n_l-n_h)*l_numerator**n_l
        return out

    # In these rows H denotes H'=D*H_original, while K is still unscaled.
    rows = [clear_l_and_h(p) for p in equations]
    def slope(i, t_degree, h_degree, divisor=1):
        p=coefficient(coefficient(rows[i],4,t_degree),7,h_degree)
        return mod_two(p,divisor).subs({2:0})

    assert slope(3,1,1)==residue.constant(1) and slope(3,1,0,2)==aa**3
    assert slope(3,0,0)==c**2*aa**2
    assert slope(5,0,1)==c*c and slope(5,0,0,2)==c*c*aa**3
    assert slope(5,1,0,4)==c*aa**2 and slope(5,1,1,4)==aa+1
    assert slope(0,0,0)==j*c*c and slope(0,1,0,4)==j*(aa+1)
    assert slope(8,0,0)==aa*aa*k and slope(8,0,1)==s
    assert coefficient(coefficient(rows[3],4,1),7,1)==Z.constant(1)
    # Before imposing B=0 the same row controls J to order 2.
    assert mod_two(coefficient(rows[0],4,0))==j*c*c

    def scale(p, use_z):
        # J=2j, H'=2h, T=(2T)/(2) or T=z*C/2. Keep each row primitive.
        if not p:
            return p
        degree=p.degrees()[4]
        out=Z.constant(0)
        for m,v in p.to_dict().items():
            new=list(m)
            if use_z:
                new[1]+=m[4]
            out+=Z.from_dict({tuple(new):v*2**(degree-m[4]+m[0]+m[7])})
        return primitive_at_two(out)

    def clear_both(p):
        degree=max(m[6]+m[9] for m in p.to_dict())
        out=Z.constant(0)
        for m,v in p.to_dict().items():
            nl,nk=m[6],m[9]
            mon=list(m)
            mon[6]=mon[9]=0
            out+=Z.from_dict({tuple(mon):v})*D**(degree-nl-nk)*l_numerator**nl*k_numerator**nk
        constant=coefficient(out,7,0)
        slope=coefficient(out,7,1)
        assert out.degrees()[7]<=1 and not slope%D
        return constant+(slope//D)*H

    eliminated=[scale(clear_both(p),False) for p in equations]
    assert mod_two(eliminated[0]).subs({2:0})==(j+aa)*c*c
    difference=eliminated[9]-eliminated[8]
    mod_two(difference,4)
    determinant=mod_two(difference//4-eliminated[8])
    assert not determinant%b
    assert (determinant//b).subs({2:0}).compose(
        aa,c,b,aa,t,e,l,h,s,k)==aa**4

    # B=2b, hence the unscaled 8th row forces K in 2O, even if D/2 is tiny.
    shifts=list(Z.gens())
    shifts[2]=2*B
    shifts[9]=2*K
    final=[primitive_at_two(scale(p,True).compose(*shifts)) for p in rows]
    W=Laurent(('a','z','b','q','s'),8)
    ar,zr,br,qr,sr,ia,iz,*_=W.ring.gens()
    zero=W.ring.constant(0)
    point=[ar,zr**2,br,ar,zr,qr-1,zero,ar**3+ar**2*zr,sr,(ar+zr)*sr]
    pivots=[(5,7,iz**4),(3,1,ia**2*iz**2),(0,0,iz**4),(8,9,ia**2)]
    for pos,(row,col,inv) in enumerate(pivots):
        assert not W.bit(W.eval(final[row],point),0)
        assert W.bit(W.red(W.eval(final[row].derivative(col),point)*inv),0)==W.ring.constant(1)
        assert all(not W.bit(W.eval(final[row].derivative(after),point),0)
                   for _,after,_ in pivots[pos+1:])
    # On the torus a,C,z != 0, these four equations globally force this point mod 2.
    fq=[mod_two(p) for p in final]
    assert fq[5]==c*c*(aa**3+h+aa**2*t)
    assert fq[3]==c*(c*aa**2+t*(aa**3+h))
    assert fq[0]==c*c*(j+aa)
    assert fq[8].compose(aa,t*t,b,aa,t,e,l,aa**3+aa*aa*t,s,k)==aa*aa*(k+(aa+t)*s)
    for bit in (1,2):
        for row,col,inv in pivots:
            err=W.bit(W.eval(final[row],point),bit)
            point[col]+=2**bit*W.bit(W.red(inv*err),0)
        assert all(not W.bit(W.eval(final[row],point),bit) for row,_,_ in pivots)
    assert W.bit(W.eval(final[6],point),2)==W.bit(W.red(ar**4*zr**3),0)
    print('The unit C branch with B nonunit forces 2T, a and z units and B/2 integral.')
    print('After exchanging the K pivot the unused sixth row divided by 4 is a^4*z^3 modulo 2.')


if __name__ == '__main__':
    check()
