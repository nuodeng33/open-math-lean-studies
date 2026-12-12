"""Transverse A and C sign changes on the same real degree-32 target."""
from fractions import Fraction as Q
from flint import fmpq
from a_quartic_exceptional import (Y,Yw,M,cf,mono,add,sub,mul,scale,coef,src,red,reduced)
from c_wall_duals import WITNESS,boundary,third_wall,data


def aval(P,point):
    vv=P.subs({j:fmpq(str(a)) for j,a in enumerate(point,1)})
    return [Q(str(cf(vv,j))) for j in range(33)]


def lift(P,h):
    # Return two residuals, or reconstruct the full 31-entry A chart at t=0.
    S=list(reversed(src.ssqrt(src.reverse_series(P,32,17))[:17]))
    R=sub(P,mul(S,S))
    p,q=S[14],S[13]
    H=p*q-4*S[11]/3
    i=R[15]/(2*H)
    k=H/h
    a,b=(p-h)/4,(q-k)/4
    e=add(mono(4),[0,b,a])
    e2=mul(e,e)
    e3=mul(e,e2)
    L=add(e,[0,k,h])
    Z=sub(S,mul(e3,L))
    yo=coef(Z,12)
    Z=sub(Z,scale(yo,e3))
    m0,n0,g0=[coef(Z,j) for j in (10,9,7)]
    o=((2*b+k)*m0+(2*a+h)*n0-g0)/(2*H)
    m,n=m0-h*o,n0-k*o
    J=[0,n,m]
    q0=[10*a*a-S[12]-p*(5*a-p),5*b-q,5*a-p,0,Q(1)]
    F=sub(add(mul(e2,e3),scale(Q(5,2),mul(e3,J))),mul(S,q0))
    assert coef(F,15)==2*H
    r=(R[14]-i*coef(F,14))/(2*i*h)
    cond=(R[13]-i*coef(F,13)-2*i*r*k,
          R[11]-i*coef(F,11)-2*i*r*(S[11]-12*a*b))
    if any(cond):
        return cond,None
    mid=add(S,scale(-i/2,q0),[r*i])
    point=[Q(0)]*31
    point[1:5]=[a,b,m,n]
    point[8]=r
    point[11]=i
    point[13:17]=[h,k,o,yo-o]
    low=sub(mid,aval(M,point))
    point[17:25]=[coef(low,j) for j in (8,6,5,4,3,2,1,0)]
    assert not sub(mid,aval(M,point))
    for row,col,pivot in [(12,26,1),(10,6,2*i),(9,7,2*i),(8,27,1),
                          (7,8,i),(6,10,-2*i),(5,11,-2*i),(3,13,i),
                          (4,28,1),(2,29,1),(1,30,1),(0,31,1)]:
        point[col-1]=(P[row]-aval(Yw,point)[row])/pivot
    assert not sub(P,aval(Y,point))
    return cond,point


def joint(j,h):
    ev=third_wall if j==4 else lambda x:boundary(x,j)
    t=list(map(Q,WITNESS))
    slots=(21,3 if j==4 else 19)
    def trial(dx,dy):
        tt=t[:]
        tt[slots[0]]+=dx
        tt[slots[1]]+=dy
        P=ev(tt)
        return *lift(P,h),tt,P
    g0=trial(0,0)[0]
    a,b=sub(trial(1,0)[0],g0)
    c,d=sub(trial(0,1)[0],g0)
    det=a*d-b*c
    x=(g0[1]*c-g0[0]*d)/det
    y=(g0[0]*b-g0[1]*a)/det
    cond,aa,cc,P=trial(x,y)
    assert not any(cond) and cc[20]==0 and aa[0]==0 and aa[11]
    rows=[]
    for jj in range(31):
        tt=cc[:]
        tt[jj]+=101
        rows.append([red(u/101) for u in sub(ev(tt),P)]+[0]*33)
    mat=[row[:31] for row in rows]
    jac=[list(map(red,aval(Y.derivative(jj),aa)[:31])) for jj in range(1,32)]
    da=src.det_mod(jac,101)[0]
    dc=src.det_mod(mat,101)[0]
    rank=len(reduced(jac[1:]+mat[:20]+mat[21:],31)[1])
    print(j,h,'offsets',x,y,'determinants',red(det),da,dc,'rank',rank,'i',aa[11])
    expected={1:(97,9,29),2:(97,54,39),4:(64,1,100)}
    assert rank==31 and (red(det),da,dc)==expected[j]
    assert aa[11]<0 and cc[17]!=0
    # The A prefix guard is allowed to vanish at t=0. Its quadratic coefficient
    # is a unit, so both sides over nearby nonzero t lie in the circuit chart.
    a0,b0,m,n=aa[1:5]
    leading=-a0**3*n+a0**2*b0*m-b0**2*n+Q(5,2)*m*n-2*aa[7]
    assert leading and aa[13]*aa[14]
    coeff=cc[:]
    if j==4:
        coeff[3]=coeff[0]*coeff[1]/2
    C,M0,_=data(coeff)
    A,B=C[6],C[5]
    k,l=M0[10]-A,M0[9]-B
    hp=C[3]-A*l-B*k+2*k*l
    assert hp==(-24 if j==4 else -12)
    # Varying the two indicated readouts gives exactly these affine directions.
    D1,D2=mul(C,C),scale(1 if j==4 else -2,mul(C,mono(3)))
    assert not sub(trial(1,1)[3],add(trial(0,0)[3],D1,D2))
    S=list(reversed(src.ssqrt(src.reverse_series(P,32,17))[:17]))
    U,V=2*A-S[14],2*B-S[13]
    assert det==(V-aa[14]*U/h)*(1 if j==4 else -2)
    return aa,cc,P


if __name__=='__main__':
    for j in [1,2,4]:
        joint(j,Q(3))
