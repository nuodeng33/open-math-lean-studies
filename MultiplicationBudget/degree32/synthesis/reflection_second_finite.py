"""Finite t,c and at least one of x,u polar in the second pencil.
Eliminate only with constant pivots. The unscaled labels are independent.
"""
from reflection_second_shift import (
    a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,labels,Z,O,ctx,H,eta,
    C,A,B,E,h0,h1,degree,base,lin
)

from reflection_octic_alpha_pole import coeff


def tango(pp):
    return ctx.from_dict({mm:cc for mm,cc in pp.to_dict().items() if degree(mm)+mm[8]==1})


def fbase(pp):
    return base(pp).subs({8:0})


lower=[tango(pp) if idx in [4,5,7,8,10] else fbase(pp) for idx,pp in enumerate(E[4:],4)]
pairs=[(0,1),(2,3),(8,9),(10,11),(15,14),(18,19),*[(jj+1,jj) for jj in range(21,39,4)]]
def proj(A,B):
    cut={}
    if not A:
        cut.update({ii:0 for ii,jj in pairs[3:]})
    if not B:
        cut.update({jj:0 for ii,jj in pairs[3:]})
    if not A or not B:
        cut.update({ii:0 for ii in (12,16,*range(23,41,4))})
    return [vv.subs(cut) for vv in [lin(h0),lin(h1),H,*lower]]
def plug(vv,idx,val):
    args=list(ctx.gens());args[idx]=val
    return vv.compose(*args)
def system(rows,sub0,pivots):
    vv=[pp.subs(sub0) for pp in rows]
    used=[]
    for ii,jj in pivots:
        pp=vv[ii]
        cf=pp.derivative(jj)
        assert cf.is_constant() and cf,(ii,jj,cf)
        vv=[plug(ww,jj,ctx.gen(jj)-pp/cf) for ww in vv]
        used.append(jj)
    assert all(not vv[ii] for ii,jj in pivots)
    assert all(pp.degrees()[jj]<=0 for pp in vv for jj in used)
    return vv

def symmetry():
    args=list(ctx.gens())
    for ii,jj in pairs:
        args[ii],args[jj]=args[jj],args[ii]
    R=proj(True,True)
    assert [pp.compose(*args) for pp in R]==[R[jj] for jj in [0,1,2,3,5,4,6,8,7,9]]
    assert all(all(degree(mm)+mm[8]>=1 for mm in E[ii].monoms()) for ii in [4,5,7,8,10])
    assert coeff(A,3)==-8*a and coeff(B,3)==-8*b and coeff(C,3)==40*a*b-n/3
    assert E[3].derivative(6)==h1+3*(a*g+b*f)-x*H/2
    print('Leading equations symmetric, high three coefficients checked.')


def both():
    R=proj(True,True)
    # x-pole. n solved by H. Solve for j if the u term survives.
    low=[(3,31),(4,30),(5,29),(6,27),(7,26),(8,25),(9,23)]
    for sub0,high in [
        ({0:0,1:0},[]),
        ({},[(10,16)]),
        ({2:0,3:0},[(10,16)])]:
        rows=[plug(vv,20,6*R[1]) for vv in R]+[-2*R[1]+3*(a*g+b*f)+80*a*b*u]
        system(rows,sub0,[(2,12)]+high+low)
    # u-pole, x finite
    rows=[plug(vv,20,x*H) for vv in R]+[R[1]-x*H/2,R[0]+x*x*H/3]
    system(rows,{2:0,3:0},[(10,16),(11,39)]+low)
    # independent of the high a,b,f,g values and any extra terms not using the pivot slots
    assert R[2].derivative(12)==1 and R[1].derivative(16)==O/2
    assert R[0].derivative(39)==1
    system(R,{},low)
    print('Both label columns: constant pivots.')


def one():
    R=proj(False,True)
    # Only s survives on side A
    system(R,{0:0,2:0,8:1,20:0},[(4,40),(7,36),(3,9),(6,37),(9,33),(5,29),(8,25)])
    # a=b=0 and f=1
    v=system(R,{0:0,1:0,2:1,20:0},[(4,36),(7,32),(3,37),(6,33),(5,29),(8,25)])
    assert v[9].derivative(19)
    # a=1. Either H=0 or f=g=0, eta=2*h1
    for flag in [False,True]:
        vs=[plug(vv,20,2*R[1] if flag else Z) for vv in R]
        sub0={0:1,2:0,3:0} if flag else {0:1,1:0,3:0}
        if flag:
            vs+=[R[1]-60*b*x,R[0]+40*b*x**2]
        v=system(vs,sub0,[(4,32),(7,28),*([(10,14),(11,19)] if flag else [(1,14)]),
                         (3,33),(5,29),(8,25)])
        assert v[6].derivative(37).derivative(8)==-1
    print('One label column: three charts and the extra residuals checked.')


def neither():
    R=proj(False,False)
    assert R[1]==(45*m-120*labels[4])*a*b
    # A purely s, with b=1 or b=0 and g=1
    assert R[3].subs({0:0,2:0,8:1,20:0})==2*r
    v=system(R,{0:0,2:0,8:1,1:1,20:0},[(3,9),(4,40),(7,36),(5,32),(8,28)])
    assert v[6]
    v=system(R,{0:0,2:0,8:1,1:0,3:1,20:0},[(3,9),(4,40),(7,36),(8,32)])
    assert v[6]
    # Neither pure, a=b=0, f=g=1
    vs=[(R,{0:0,1:0,2:1,3:1,20:0},[(3,5),(6,7),(4,36),(7,32)],9,3)]
    # a=b=1 f=g=0
    dual=[plug(vv,20,2*R[1]) for vv in R]+[360*R[0]+4*R[1]**2]
    vs.append((dual,{0:1,1:1,2:0,3:0},[(10,17),(3,36),(4,32),(7,28)],6,1))
    for rows,sub0,pivots,idx,mult in vs:
        v=system(rows,sub0,pivots)
        assert not v[5]%(s-r)
        q0=mult*v[5]/(s-r)
        assert q0.derivative(40)==1
        assert plug(v[idx],9,s) and plug(v[idx],40,labels[20]-q0)
    print('No label: pure direction, diagonal and complementary charts checked.')


if __name__=='__main__':
    symmetry()
    both()
    one()
    neither()
