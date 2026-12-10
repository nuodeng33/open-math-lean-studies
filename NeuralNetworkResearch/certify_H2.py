"""Exact rational branch-and-bound enclosure of the uniform two-atom quadrant optimum.
The upper bound is for a box containing a global optimum (stationarity of the
fixed-code trial), not for all arbitrary parameters in that box.
"""
from fractions import Fraction as F
from heapq import heappush, heappop
from itertools import count
from time import perf_counter

Z=F(0); ONE=F(1)
square=[(Z,Z),(ONE,Z),(ONE,ONE),(Z,ONE)]
def dot(u,v): return u[0]*v[0]+u[1]*v[1]
def unit(p): return ((1-p*p)/(1+p*p),2*p/(1+p*p))
def cut(poly,a,b,c):
    if not poly:return []
    out=[]
    prev=poly[-1]; fp=a*prev[0]+b*prev[1]+c
    for cur in poly:
        fc=a*cur[0]+b*cur[1]+c
        if fp*fc<0:
            t=fp/(fp-fc)
            out.append((prev[0]+t*(cur[0]-prev[0]),prev[1]+t*(cur[1]-prev[1])))
        if fc>=0:out.append(cur)
        prev,fp=cur,fc
    return out

def integral_sq(poly,u,c):
    # Exact integral of (u.h+c)^2 via barycentric second moments.
    if len(poly)<3:return Z
    o=poly[0]; f0=dot(u,o)+c; ans=Z
    for a,b in zip(poly[1:],poly[2:]):
        det=abs((a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0]))
        if not det:continue
        f1=dot(u,a)+c;f2=dot(u,b)+c
        ans+=det*((f0+f1+f2)**2+f0*f0+f1*f1+f2*f2)/24
    return ans

def gain(p,r):
    u=unit(p);v=unit(r)[::-1];rho=dot(u,v)
    if rho==1:return integral_sq(cut(square,*u,-ONE),u,-ONE)
    w=(v[0]-rho*u[0],v[1]-rho*u[1]);z=(u[0]-rho*v[0],u[1]-rho*v[1]);
    s1=cut(cut(square,*u,-ONE),-w[0],-w[1],ONE-rho)
    s2=cut(cut(square,*v,-ONE),-z[0],-z[1],ONE-rho)
    both=cut(cut(square,*w,rho-ONE),*z,rho-ONE)
    return integral_sq(s1,u,-ONE)+integral_sq(s2,v,-ONE)+integral_sq(both,u,-ONE)+integral_sq(both,w,rho-ONE)/(1-rho*rho)

def certify(tol=F(1,10**9)):
    assert gain(F(1,3),F(1,3))==F(110,21609)
    # tan(theta/2) for a numerical discovery point, rounded rationally;
    # it is just an independently feasible lower bound.
    p=F(358975,10**6)
    best=gain(p,p); best_point=(p,p)
    # [0,5/12] contains [0,sqrt(2)-1] since (17/12)^2>2.
    assert F(17,12)**2>2
    heap=[]; seq=count(); visited=0; pruned=0; final_upper=best
    def add(x,y,h):
        nonlocal visited,best,best_point,pruned,final_upper
        center=(x+h/2,y+h/2)
        # exchange of p,r is reflection, only evaluate one triangular half
        val=gain(*center);visited+=1
        if val>best:best=val;best_point=center
        # fixed optimal code Taylor: sum z <=1/2, area support <1/4,
        # maximum angle change <= h, second derivative >=-5 h^2/2,
        # hence integrated Taylor deficit <=5 h^2/16.
        upper=val+F(5,16)*h*h
        if upper<=best+tol:
            final_upper=max(final_upper,upper);pruned+=1
        else:heappush(heap,(-upper,next(seq),x,y,h))
    add(Z,Z,F(5,12))
    while heap:
        neg,_,x,y,h=heappop(heap); upper=-neg
        if upper<=best+tol:
            final_upper=max(final_upper,upper);pruned+=1;continue
        h/=2
        for dx,dy in [(Z,Z),(Z,h),(h,Z),(h,h)]:
            xx,yy=x+dx,y+dy
            if xx>yy:continue  # reflection of the off-diagonal square
            add(xx,yy,h)
    upper=max(best,final_upper)
    assert upper-best<=tol
    print('boxes evaluated:',visited,'pruned:',pruned)
    print('best grid point:',best_point)
    print('H2 lower:',best,'~',float(best))
    print('H2 upper:',upper,'~',float(upper))
    return best,upper
if __name__=='__main__':
    t0=perf_counter(); lo,hi=certify()
    # outward rational decimal rounding of the certified interval
    den=10**12
    l=(lo*den).__floor__();h=(hi*den).__ceil__()
    print('decimal bracket:',f'{l}/{den}',f'{h}/{den}')
    # eta_2^3 = 3 (H2-M). M bounds from rational sqrt2 enclosure.
    sqrtlo=F(1414213562373095,10**15);sqrthi=F(1414213562373096,10**15)
    assert sqrtlo*sqrtlo<2<sqrthi*sqrthi
    Mlo=(sqrtlo-1)**4/6;Mhi=(sqrthi-1)**4/6
    etal=F(89678,10**6);etah=F(89679,10**6)
    assert etal**3<3*(lo-Mhi)<3*(hi-Mlo)<etah**3
    print('eta_2 bracket:',etal,etah)
    print('seconds:',perf_counter()-t0)
