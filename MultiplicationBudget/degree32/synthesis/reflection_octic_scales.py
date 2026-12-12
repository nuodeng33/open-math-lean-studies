"""Both octic pencils: supports, closed cones and the two forcing columns."""
from reflection_octic_pencil import (
    Et,P1,ctx,Matrix,rays,mixed,a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,labels,Z,
    check_shape
)
even=(1,5,8)
odd=(2,6,9)
slots=[2,3,5,4,7,6,9,8,10,11]+list(range(32,11,-1))

def scalar(h,vec):
    return sum(ii*jj for ii,jj in zip(h,vec,strict=True))

def weight(mm,second):
    rr=ss=0
    uu=mm[0]+mm[2]+mm[8]
    vv=mm[1]+mm[3]+mm[9]
    odd_degree=vv
    for nn,missing in zip(mm[10:],slots,strict=True):
        if nn:
            rr+=nn*missing
            odd_degree+=nn*(missing%2)
            ss+=nn*(((missing+1)//2)%2 if second else missing%2)
    if second and odd_degree>1:
        return None
    return (rr,ss,uu,vv)

def initial(strict,weak,second,indices,shift,expected=None,sub=None):
    extr=rays(strict+weak)
    assert extr and Matrix(extr).rank()==4 and Matrix(strict+weak).rank()==4
    # A gap can vanish iff its zero rays together meet all strict inequalities.
    cache={}
    def is_lead(mm):
        power=weight(mm,second)
        if power is None:
            return False
        if power in cache:
            return cache[power]
        gap=tuple(ii-jj for ii,jj in zip(power,shift,strict=True))
        if sub:gap=sub(gap)
        zero=[]
        for vec in extr:
            d0=scalar(gap,vec)
            assert d0>=0,(vec,gap,power)
            if d0==0:zero.append(vec)
        yes=not any(all(scalar(h,vec)==0 for vec in zero) for h in strict)
        cache[power]=yes
        return yes
    fields=[ctx.from_dict({mm:cc for mm,cc in Et[idx].to_dict().items() if is_lead(mm)}) for idx in indices]
    if expected is not None:
        assert fields==expected,[vv-qq for vv,qq in zip(fields,expected)]
    print('rays',len(extr),'weights',len(cache),'retained',sorted(vv for vv in cache if cache[vv]))
    return fields

def check_scales(second):
    strict=[(1,0,0,0),(0,1,0,0),(0,0,1,0)]
    weak=[(6,int(second),-1,0)]
    if not second:
        strict.append((0,0,0,1))
        weak.append((0,0,-1,2))
    gap=[(-5,-1,1,1),(-2,-int(second),3,0),(2,-int(second),1,0)]
    high=[(3,1-int(second),2,-1),(7,1-int(second),0,-1)]
    print('Second pencil',second)
    initial(strict+gap,weak,second,mixed,(5,1,0,0),[n*P1[idx].derivative(12) for idx in mixed])
    initial(strict+weak,[(0,0,0,1)] if second else [],second,even,(0,0,1,0),[P1[idx] for idx in even])
    initial(strict+high,weak,second,odd,(0,0,0,1),[P1[idx] for idx in odd])


def corners(typ):
    # enforce equations by choosing valuation of normalizing element
    # fixed slot equals combo; dummy positive coordinate
    positive=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    second=typ[1]=='2'
    first_case=typ[0]=='A'
    index=3 if first_case else 2
    sigma={'A1':(3,1,2,0),'A2':(3,0,2,0),'A2s':(7,0,0,0),
           'B1':(0,0,0,2),'B1s':(6,0,0,0),'B2':(6,1,0,0)}[typ]
    def sub(gap):
        return tuple(ii+jj*gap[index] if kk!=index else 0 for kk,(ii,jj) in enumerate(zip(gap,sigma)))
    weak=[sub((5,1,-1,-1))]
    if typ=='A2':weak.append((2,0,-1,0))
    if typ=='A2s':weak.append((-2,0,1,0))
    if typ=='B1':weak.append((3,0,0,-1))
    if typ=='B1s':weak.append((-3,0,0,1))
    if typ=='B2':positive.pop()
    def get(ids,goal):
        return initial(positive,weak,second,ids,goal,sub=sub)
    print(typ)
    return get(even,(0,0,1,0)),get(odd,(0,0,0,1)),get(mixed,(0,0,1,1))


def swap(pp):
    return pp.compose(b,a,g,f,x,t,u,c,r,s,y,w,n,m,p,q,j,i,k,l,*labels)


def group(head,flip=False):
    rr=head[0 if not flip else 1]+head[2]
    return [swap(rr0) if flip else rr0 for rr0 in rr]


d00=[P1[idx] for idx in even+mixed]


def columns():
    # Use the first pencil at the crossover as a formal extraction.
    B1=corners('B1')
    assert B1==corners('B1s')
    P=[pp.subs({10:0,15:0})-vv for pp,vv in zip(group(B1),d00)]
    Q=[pp.derivative(15) for pp in group(B1)]
    for col,j0 in [(P,2),(Q,0)]:
        for idx,pp in enumerate(col):
            for mm in pp.monoms():
                assert mm[1]+mm[3]+mm[9]==j0+int(idx>=3)
                assert all(not ee or ii in (1,3,4,5,6,7,9) for ii,ee in enumerate(mm))
    B2=corners('B2')
    A1,A2=corners('A1'),corners('A2')
    assert A2==corners('A2s')
    for head in [B1,B2]:
        assert head[1]==[P1[idx] for idx in odd]
    for head in [A1,A2]:
        assert head[0]==[P1[idx] for idx in even]
    for idx,(vv,pp,qq) in enumerate(zip(d00,P,Q)):
        if idx>=3:
            assert swap(vv)==vv
        extra=-y**3*P1[6]/512 if idx==7 else Z
        assert group(B1)[idx]==vv+pp+(q-7*y*m/8+35*y**3/128)*qq+extra
        assert group(B2)[idx]==vv+(q-7*y*m/8)*qq
        assert group(A1,True)[idx]==vv-w*pp/8
        assert group(A2,True)[idx]==vv-w*pp/8+(p-7*w*m/8)*qq
    return P,Q


def finite_s():
    sub={ii:0 for ii in list(range(4))+list(range(10,41))}
    for idx,goal in [(4,2*s*r),(5,(2*c+4)*s+r**2),
                     (8,(-3*t**2-6*t-4*c-1)*s-2*r**2)]:
        assert Et[idx].subs(sub)==goal
    assert len(ctx.gens())==41
    assert Et[5].derivative(9).derivative(9)==2
    assert (3*t+3)**2-30==3*(3*t**2+6*t-7)


def polar_s():
    correction=Et[7]+(4*b+w/12)*Et[5]-y*Et[6]/12
    assert Et[4].derivative(9)==2*s
    assert correction.degrees()[8]<=1
    for idx,pp in enumerate(Et):
        assert pp.degrees()[6]<=int(idx in (1,2,3))
    for idx,degree,goal in [
            (4,1,2*r),(6,2,-3*b-w/8),(9,2,6*b-g+w/4),
            (7,1,(-4*c+32)*b-(2*t+2)*g-4*r+(4*b+w/12)*(2*c+4))]:
        pp=correction if idx==7 else Et[idx]
        assert pp.degrees()[8]==degree and pp.degrees()[6]<=0
        for mm in pp.monoms():
            assert (mm[1]+mm[3]+mm[9]+sum(mm[jj] for jj in (11,12,14,16,19))+
                    sum(mm[20+jj] for jj in range(1,21,2)))%2==1
        # The only non-negligible odd label at this scale is w.
        top=ctx.from_dict({mm:cc for mm,cc in pp.to_dict().items()
                           if mm[8]==degree and not any(mm[jj] for jj in (0,2,10,*range(12,41)))
                           and mm[1]+mm[3]+mm[9]+mm[11]==1})
        assert top==s**degree*goal


if __name__=='__main__':
    check_shape()
    for second in [False,True]:
        check_scales(second)
    columns()
    finite_s()
    polar_s()
    print('Common columns P,Q and the last-row correction verified.')
