"""Alpha-polar octic chart. Rational tests with no arithmetic specialization."""
import sympy as sp
from reflection_octic_constant_pole import rows11,columns,combinations,det,Et,ctx
from reflection_octic_pencil import (a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,
                                     labels,v0,Z,O)

H=120*a*b+n
h1=Et[0].derivative(4).subs({4:0})
h0=Et[0].subs({4:0})


def coeff(pp,jj):
    return ctx.from_dict({mm[:4]+(0,)+mm[5:]:cc for mm,cc in pp.to_dict().items() if mm[4]==jj})


def structural():
    assert Et[0]==-H*x**2/6+h1*x+h0
    assert all(not ee or ii not in (5,6,7,8,9) for ii,ee in enumerate(Et[0].degrees()))
    for pp in Et[4:]:
        assert not pp.derivative(6)
        for jj in range(1,int(pp.degrees()[4])+1):
            assert not coeff(pp,jj)%(H**jj)
    assert all(Et[ii].degrees()[4]<=3 for ii in (1,2,3))
    assert Et[1].derivative(6)==f and Et[2].derivative(6)==g
    assert Et[3].derivative(6).derivative(4)==-H/2
    assert coeff(Et[1],3)==-8*a and coeff(Et[2],3)==-8*b
    assert coeff(Et[3],3)==40*a*b-n/3
    # Replace x*H by an independent small odd slot (the spare variable y0).
    assert all(pp.degrees()[20]<=0 for pp in Et)
    def unbundle(pp):
        return sum((coeff(pp,ii)/(H**ii)*labels[0]**ii for ii in range(int(pp.degrees()[4])+1)),Z)
    vv=[unbundle(pp) for pp in Et[4:]]
    e4,e5,e6,e7,e8,e9,e10=vv
    assert e4.derivative(9)==2*s
    assert e5.derivative(7)==2*s and e5.derivative(9).derivative(9)==2
    assert e6.derivative(7)==2*r+(2*a-y/4)*labels[0]/3
    assert e6.derivative(9).derivative(8)==-4*a+y/2
    assert e5.derivative(8).derivative(8)==-6*a-y/4
    assert e6.derivative(8).derivative(8)==-6*b-w/4
    other=e7+(4*b+w/12)*e5-y*e6/12
    assert other.degrees()[8]<=1
    assert other.derivative(7).derivative(8)==4*b+w/6
    assert other.derivative(7).derivative(9)==-4*a-y/6
    # For the preliminary estimates on s,r the only odd slot not negligible
    # against max(w,b,g,r) could be w itself. h0,h1 have no linear term left.
    for pp in [h1,h0]:
        assert all(not mm[8] and not mm[9] for mm in pp.monoms())
        assert all(sum(mm[idx] for idx in [1,3,11,12,14,16,19,*range(21,41,2)])%2
                   for mm in pp.monoms())
        assert not any(not any(mm[idx] for idx in (0,2,10,*range(12,41))) and
                       mm[1]+mm[3]+mm[11]==1 for mm in pp.monoms())
    print('All positive x degrees in rows 4..10 divide by the corresponding powers of H.')


def limit(J):
    hh=rows11(J)
    T=-hh[0].derivative(4).subs({4:0})-H
    assert T==m*(20*b**3) or T==m*b
    assert hh[0].derivative(4).derivative(4)==-H/3
    assert hh[3].derivative(6)==-x*H/2-H+3*(a*g+b*f)-T
    out=[H,-8*a+u*f,-8*b+u*g,40*a*b-n/3+u*(2*T+3*(a*g+b*f))]
    for pp in hh[4:]:
        vv=pp.derivative(4)
        assert not vv%H and not vv.derivative(4)
        out.append(pp.subs({4:0})-6*T*(vv/H))
    return out,T


def show0(pp):
    return sp.sympify(str(pp).replace('^','**'))


def unforced(hh):
    # r alone as B, or s alone in the unforced A, gives the same quadratic.
    assert hh[6].subs({1:0,3:0})==(2*c+4)*r
    assert hh[9].subs({1:0,3:0})==(-3*t**2-6*t-4*c-1)*r
    assert hh[5].subs({0:0,2:0,13:0})==(2*c+4)*s
    assert hh[8].subs({0:0,2:0,13:0})==(-3*t**2-6*t-4*c-1)*s


def constant_pole(hh,T,tag):
    P,Q=(m,Z) if tag=='P' else (Z,m)
    sub={3:1,8:0,9:0,12:0}
    assert hh[5].derivative(7)==2*s
    assert hh[6].derivative(7)==2*r
    assert hh[9].derivative(7).subs(sub)==40*b-2*t-2
    assert hh[4].derivative(7)==2*T
    assert hh[8].derivative(7).subs(sub)==40*a-2*f*(t+1)+60*b**2*P-P/3+Q
    # after n=-120ab and T=0
    vv=hh[7].derivative(7).compose(a,b,f,O,x,t,u,c,Z,Z,y,w,-120*a*b,m,p,q,j,i,k,l,*labels)
    assert vv==-2*f/3-2*T  # the last summand drops because T=0 from row 4


def unit(eqs,names):
    basis=sp.groebner(list(map(show0,eqs)),*sp.symbols(names),domain=sp.QQ)
    assert list(basis)==[1]


def low_rows(hh):
    for sub,idxs in [({0:0,1:0,3:1,12:0},[2,8,13]),({3:0,1:1,2:0,13:0},[0,8])]:
        def tr(pp):
            return pp.compose(a,b,f,g,x,t,u,c,s,r,y,w,-120*a*b,m,p,q,j,i,k,l,*labels).subs(sub)
        ll=[tr(pp) for pp in hh]
        ma=[]
        for ii in (4,5,7,8,10):
            row=[ll[ii].derivative(idx) for idx in idxs]
            assert ll[ii]==sum((rr*ctx.gens()[jj] for rr,jj in zip(row,idxs)),Z)
            ma.append(row)
        unit([ll[6],ll[9]]+[det(row) for row in combinations(ma,len(idxs))],'r c t')


def general(hh,tag):
    ff=-5*b**2/2 if tag=='P' else -O/8
    ll=[pp.compose(b*ff,b,ff,O,x,t,8*b,c,s,r,y,w,-120*b*b*ff,O,p,q,j,i,k,l,*labels) for pp in hh]
    assert not any(ll[:4])
    ma=[[ll[ii].derivative(8),ll[ii].subs({8:0})] for ii in (4,5,7,8,10)]
    assert all(not rr[0].derivative(8) for rr in ma)
    polys=[ll[6],ll[9]]+[det(row) for row in combinations(ma,2)]
    h2=3*t**2+6*t-7
    h3=3*t**3-6*t**2+9*t-4
    h6=12*t**6-48*t**5+95*t**4-104*t**3+78*t**2-36*t+7
    assert sp.Poly(show0(h6),sp.Symbol('t'),domain=sp.QQ).is_irreducible
    assert v0[0].resultant(v0[1],7)==256*h2*h3*h6/9
    unit(polys+[h3],'r b c t')
    b0,g0,r0=v0
    def ins(pp):
        assert all(not ee or ii in (1,5,7,9) for ii,ee in enumerate(pp.degrees()))
        deg=max(mm[1]+mm[9] for mm in pp.monoms())
        return sum((cc*b0**mm[1]*r0**mm[9]*g0**(deg-mm[1]-mm[9])*t**mm[5]*c**mm[7]
                    for mm,cc in pp.to_dict().items()),Z)
    assert not ins(ll[6]) and not ins(ll[9])
    eqs=[ins(vv) for vv in polys[2:]]
    eqs=sorted([vv/vv.gcd(g0**10) for vv in eqs],key=lambda vv:vv.total_degree())
    gd=Z
    for vv in eqs[1:]:
        gd=gd.gcd(eqs[0].resultant(vv,7))
    expected=h2*(h3*h6)**8 if tag=='P' else h2
    assert gd*expected.leading_coefficient()==expected*gd.leading_coefficient() and gd
    print(tag,'two sparse charts and the cubic locus give QQ units. Projection gcd degree',gd.total_degree())


if __name__=='__main__':
    structural()
    for tag,J in zip(['P','Q'],columns()):
        hh,T=limit(J)
        unforced(hh)
        constant_pole(hh,T,tag)
        low_rows(hh)
        general(hh,tag)
