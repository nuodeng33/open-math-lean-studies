"""Octic constant pole with x,t bounded. Row cancellation and first tangent."""
from itertools import combinations
from reflection_octic_rank import (det,columns,d00,a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,
                                   labels,Z,O,P1,ctx,odd)
from reflection_octic_pencil import Et,mixed
from reflection_octic_scales import even


def base(pp):
    return pp.compose(a,b,f,g,Z,t,2*t,Z,Z,Z,y,w,n,m,p,q,j,i,k,l,*labels)


def slopes():
    assert all(pp.degrees()[7]<=int(ii>=4) for ii,pp in enumerate(Et))
    for ii in range(4):
        assert not base(Et[ii+7].derivative(7)+Et[ii])
    assert Et[4].derivative(7)==-x*(120*a*b+n)/3
    assert Et[5].derivative(7)==2*s
    assert Et[6].derivative(7)==2*r+(2*a-y/4)*x*(120*a*b+n)/3
    assert Et[4].derivative(9)==2*s
    assert Et[5].derivative(9).derivative(9)==2
    assert Et[6].degrees()[9]==1 and Et[6].derivative(9).derivative(8)==-4*a+y/2
    assert Et[5].derivative(8).derivative(8)==-6*a-y/4
    assert Et[6].derivative(8).derivative(8)==-6*b-w/4
    comb=Et[7]+(4*b+w/12)*Et[5]-y*Et[6]/12
    assert comb.degrees()[8]==1
    assert comb.derivative(7).derivative(8)==4*b+w/6
    assert comb.derivative(7).derivative(9)==-4*a-y/6
    assert Et[9].derivative(7).degrees()[8]<=1
    oddslots=[1,3,9,11,12,14,16,19,*range(21,41,2)]
    def leading(pp,deg):
        return ctx.from_dict({mm:cc for mm,cc in pp.to_dict().items()
                              if mm[8]==deg and mm[7]==0 and not any(mm[idx] for idx in (0,2,10,*range(12,41)))
                              and sum(mm[idx] for idx in oddslots)==1})
    for pp in (Et[4],Et[6],Et[9],comb):
        assert all(sum(mm[idx] for idx in oddslots)%2 for mm in pp.monoms())
    assert leading(Et[4],1)==2*s*r
    assert leading(Et[6],1)==0
    assert leading(Et[9],2)==s**2*(6*b-g+w/4)
    assert leading(comb,1)==s*(48*b+w/3-(2*t+2)*g-4*r)
    print('Exact slopes and four simultaneous cancellations at x=0,u=2t.')


def rows11(col):
    out=[Z]*11
    for idx in odd:
        out[idx]=P1[idx]
    for idx,vv,qq in zip(even+mixed,d00,col):
        out[idx]=vv+m*qq
    return out


def first(hh,tag):
    sub={3:1,8:0,9:0}
    assert hh[5].derivative(7)==2*s
    assert hh[6].derivative(7)==2*r
    assert hh[9].derivative(7).subs(sub)==40*b-2*t-2
    P,Q=(m,Z) if tag=='P' else (Z,m)
    H=120*a*b+n
    assert hh[2].subs(sub)==-8*b*x**3-40*b*x**2-60*b*x-40*b+u+5*x**2/3+5*x+2
    assert hh[8].derivative(7).subs(sub)==40*a-2*f*t-2*f+60*b**2*P-P/3+Q
    assert hh[4].derivative(7).subs(sub)==-x*H/3
    assert hh[0].subs(sub)==-H*(x**2+6*x+6)/6+2*f/3-(x+2)*(20*b**3*P+b*Q)
    assert hh[7].derivative(7).subs(sub)==2*x*H/3+H-2*f/3+40*b**3*P+2*b*Q
    assert hh[10].derivative(7).subs(sub)==(
        80*a*b*x*t-120*a*b*x+240*a*b*t-600*a*b-6*a*t+34*a-6*b*f*t+34*b*f-2*f+
        2*x*t*n/3-x*n+2*t*n-5*n/3+(40*b**3*t-380*b**3+40*b**2-b)*P+(2*b*t-9*b+2*O/3)*Q)


def tangent(pp):
    return sum((vv*base(pp.derivative(idx)) for idx,vv in [(4,x),(6,u),(8,s),(9,r)]),Z)


def next_rows(hh):
    out=[base(hh[ii]) for ii in range(4)]
    for ii in range(4,11):
        vv=hh[ii].derivative(7)
        if ii>6:
            vv+=hh[ii-7]
        assert base(vv)==0
        # c is now the normalized direction of 1/c
        out.append(tangent(vv)+c*base(hh[ii]))
    return out


def simplify(hh):
    def put(pp,ss=Z,rr=Z):
        return pp.compose(a,(t+1)/20,f,O,x,t,u,c,ss,rr,y,w,n,m,p,q,j,i,k,l,*labels)
    ss=-put(hh[5])/2
    rr=-put(hh[6])/2
    assert put(hh[5],s,r)==2*(s-ss) and put(hh[6],s,r)==2*(r-rr)
    return [put(vv,ss,rr) for vv in hh]


def eliminate(rows,tag):
    for ii,idx,piv in [(1,0,-40),(0,12,-1),(9,6,1)]:
        row=rows[ii]
        assert row.derivative(idx)==piv
        assert all(vv.degrees()[idx]<=1 for vv in rows)
        rows=[pp-row*pp.derivative(idx)/piv for pp in rows]
    assert all(not rows[idx] for idx in (0,1,2,5,6,9))
    v3=rows[3]
    f0,m0=v3.derivative(2),v3.derivative(13)
    assert f0==8*(3*t-2)**2/45 and v3==f0*f+m0*m
    assert f0.gcd(m0)==1
    assert all(ii==5 or ee<=0 for ii,ee in enumerate(m0.degrees()))
    L=[]
    for ii in (4,7,8,10):
        pp=rows[ii]
        assert pp==pp.derivative(13)*m+pp.derivative(2)*f
        h=pp.derivative(13)*f0-pp.derivative(2)*m0
        line=[h.derivative(4),h.derivative(7)]
        assert h==line[0]*x+line[1]*c
        for vv in line:
            assert all(idx==5 or ee<=0 for idx,ee in enumerate(vv.degrees()))
        L.append(line)
    minors=[det(rr) for rr in combinations(L,2)]
    g0=Z
    for vv in minors:
        g0=g0.gcd(vv)
    assert g0==1
    print(tag,'other coefficient',m0,'minor degrees',[int(vv.total_degree()) for vv in minors],'gcd 1.')


if __name__=='__main__':
    slopes()
    for tag,col in zip(['P','Q'],columns()):
        hh=rows11(col)
        first(hh,tag)
        eliminate(simplify(next_rows(hh)),tag)
