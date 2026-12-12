"""Second reflection: incidence tests for a constant pole at finite t."""
from reflection_second_finite import (
    proj,lin,fbase,lower,A,B,C,H,eta,a,b,f,g,x,t,u,c,s,r,m,w,p,labels,O,Z,ctx,plug,system,pairs,E
)
from reflection_second_shift import sub
# Columns x perturbation, u perturbation and pole inverse.
def constant_heads():
    R=proj(True,True)
    AA=lin(A);BB=fbase(B);CC=lin(C)
    heads=[R[0],AA+2*t*f,BB+2*t*g,CC+2*t*(R[1]+3*(a*g+b*f))]
    assert all(ww.degrees()[7]<=1 for ww in lower)
    for pp,base0 in zip(lower[3:],heads):
        diff=pp.derivative(7)+base0.subs({4:0})
        assert not diff.subs({8:0,9:0,20:0})
    # first tangent use c symbol as pole direction; s,r are now the two jets
    tangent=[]
    for idx,vv in enumerate(lower):
        slope=vv.derivative(7)
        extra=Z
        if idx>=3:
            extra=heads[idx-3].derivative(4).subs({4:0})*x
            if idx==3:extra+=R[1]*x
            else:extra+=u*[f,g,R[1]+3*(a*g+b*f)][idx-4]
            if idx==6:extra-=t*x*H
        tilt=extra+slope.derivative(8)*s+slope.derivative(9)*r+slope.derivative(20)*x*H
        tangent.append(tilt+c*vv.subs({7:0,8:0,9:0,20:0}))
    return [vv.subs({4:0}) for vv in heads],tangent
def sub0(A0,B0):
    cut={}
    if not A0:
        cut.update({ii:0 for ii,jj in pairs[3:]})
    if not B0:
        cut.update({jj:0 for ii,jj in pairs[3:]})
    if not A0 or not B0:
        cut.update({ii:0 for ii in (12,16,*range(23,41,4))})
    return cut
hh,tw=constant_heads()
h0q,h1q,hH=proj(True,True)[:3]
def diff(v):
    return (v-v.subs({4:0}))/x
dh=[diff(lin(A))+u*f,diff(fbase(B))+u*g,diff(lin(C))+3*u*(a*g+b*f)]
cp=hh+[H,h1q]+dh
def tri(LA,LB,sub1,pivs):
 v=[vv.subs(sub0(LA,LB)).subs({7:1}) for vv in hh+tw]
 for idx,pp in enumerate(v):
    if not (LA and LB):assert pp.degrees()[12]<=0
 return system(v,sub1,pivs)

def checks():
    # Actual cancellation, before taking any directional part
    for idx in range(4):
        assert not sub(E[idx+7].derivative(7)+E[idx],x=0,u=2*t,s=0,r=0,y0=0)
    assert lower[0].derivative(7)==-eta/3
    assert lower[1].derivative(7)==2*s and lower[2].derivative(7)==2*r
    args=list(ctx.gens())
    for ii,jj in pairs:
        args[ii],args[jj]=args[jj],args[ii]
    for rows,order in [(hh,[0,2,1,3]),(tw,[0,2,1,3,5,4,6]),(dh,[1,0,2])]:
        assert all(pp.compose(*args)==rows[ii] for pp,ii in zip(rows,order))
    print('All four exact cancellations and both direction orders.')


def both():
    high=[(0,39),(1,38),(2,37),(3,35)]
    reg=system(cp,{},[(4,12),(5,16),(6,18),(7,19)]+high)
    assert reg[8] and not reg[8].derivative(4)
    system(cp,{},[(4,12),(5,16)]+high)
    system(cp,{2:0,3:0},[(5,16)]+high)
    tri(True,True,{},high+[(4,31),(5,30),(6,29),(7,27),(8,26),(9,25),(10,23)])
    print('Two active labels, including the divided difference at x=0.')


def one():
    rows=[vv.subs(sub0(False,True)) for vv in cp]
    assert rows[4]==120*a*b and rows[5].subs({0:1,1:0})==7*w*m/8-p
    # a=0 f=1
    reg=system(rows,{0:0,2:1},[(0,3),(1,5),(2,37),(3,19)])
    assert reg[8].subs({1:0})==7*w*m/24-p/3
    # At a nonzero x the additional equations force b=0.
    reg=system(rows,{0:0,2:1},[(0,3),(1,5),(6,6),(8,14),(3,19),(2,37)])
    assert reg[7]==16*b*x**2/3
    system(rows,{0:1,2:0,3:0},[(1,40),(0,19),(2,37),(5,14)])
    # Tangent with nonzero pole-reciprocal component
    v=tri(False,True,{0:0,2:1},[(0,3),(1,5),(2,37),(3,19),(5,8),(6,9),(8,6),(9,25)])
    assert v[7].derivative(36)==-4*b/3+w/6
    v=tri(False,True,{0:1},[(0,19),(1,40),(2,37),(5,8),(6,9),(9,25),(4,33),(7,29),(8,28)])
    assert v[3].derivative(14).derivative(5)==-2
    print('One active label: exceptional coefficient, five pivots and tangent ranks.')


def neither():
    rows=[vv.subs(sub0(False,False)) for vv in cp]
    reg=system(rows,{0:0,1:1,2:1},[(0,3),(1,5),(2,40)])
    assert reg[3]
    reg=system(rows,{0:1,1:1,2:0,3:0},[(5,24)])
    assert reg[0] and not reg[0].derivative(5)
    v=tri(False,False,{0:1,1:1},[(0,17),(1,40),(5,8),(6,9),(4,4),(7,32),(8,28)])
    assert not v[2]%(f-g)
    assert (v[2]/(f-g)).derivative(5)==-2
    assert plug(v[3],2,g) and plug(v[3],5,t+v[2]/(2*(f-g)))
    print('No active labels: both factors of the exceptional pivot checked.')


if __name__=='__main__':
    checks()
    both()
    one()
    neither()
