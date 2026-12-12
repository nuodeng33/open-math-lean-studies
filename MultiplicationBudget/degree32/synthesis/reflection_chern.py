"""Codimension at the highest odd direction and the exact sliced order."""
from sympy import Poly, symbols, expand, Rational
from reflection_rank import (z,C,D,E,V,a,b,c,d,e,g,lam,K,A,B,M,C1,N,I,J,C0,L,
                             m,h,j,y,w,f,p,q,r,s,t,o,odd,pivot_head)


def check():
    # c2 = 1-2m, so d3 gains K-2A from the prefix.
    adj=(E+a*C+b)*D+g
    full=Poly(odd.xreplace({lam:0})+adj*z**2+(K-2*A)*(C*D+C*E+V)*z**3,z)
    assert full.nth(14)==1
    solved={}
    for i,X,slope in pivot_head:
        row=expand(full.nth(i).xreplace(solved))
        assert row.diff(X)==slope
        solved[X]=expand(X-row/slope)
    R={i:expand(full.nth(i).xreplace(solved)) for i in range(1,10)}
    assert expand(solved[h].subs(m,Rational(1,2)))==expand(-(2*A+K)/3)
    assert expand(d.coeff(z,3).xreplace(solved)+K-2*A)==A*m-2*A/3-K/3
    for i,X,W in [(9,q,1-m),(8,b,1-m),(6,r,m),(5,s,m),(4,t,m),(2,g,1-2*m)]:
        assert R[i].diff(X)==W
    assert R[9].diff(J)==2*(1-m) and not R[9].has(b)
    assert all(expand(R[i].diff(J)-2*R[i].diff(q)-v)==0
               for i,v in ((8,0),(7,2*a*(1-2*m))))
    # m=0: o is always a pivot. The next three depend on deg d.
    assert R[6].diff(o)==1
    for i,X in ((5,r),(4,s),(3,t)):
        assert expand(R[i].diff(X).subs(m,0)+(2*A+K)/3)==0
    for i,X in ((4,r),(3,s)):
        assert R[i].diff(X).subs(m,0)==y
    # m=1: the critical top link is 2A+K.
    for i,X,u in ((9,I,4),(8,J,4),(7,L,4)):
        assert expand(R[i].diff(X).subs(m,1)+u*(2*A+K)/3)==0
    assert not R[9].subs(m,1).has(J,L) and not R[8].subs(m,1).has(L)
    for i,X in ((9,N),(8,I)):
        assert expand(R[i].diff(X).subs({m:1,K:-2*A})+2*(B+M+y-3*A**2))==0
    assert not R[9].subs({m:1,K:-2*A}).has(I)
    assert expand(R[8].diff(p).subs({m:1,K:-2*A,y:3*A**2-B-M}))==a
    # m=1/2: prove row seven is nonzero even after 2A+K=0.
    half={A:1,K:-2,B:3,M:4,C1:5,N:6,I:7,J:8,C0:9,L:10,a:11,y:12,f:13,
          m:Rational(1,2),p:0}
    for i,X in [(9,q),(8,b)]:
        row=expand(R[i].xreplace(half))
        half[X]=expand(X-2*row)
    assert R[7].xreplace(half)==-30026
    # Extra independent relation after the 6,5,4 rows solve r,s,t.
    dd=expand(d.coeff(z,3).xreplace(solved)+K-2*A)
    dr=-1/m
    ds=-(K+dr*dd)/m
    dt=-(M+dr*y+ds*dd)/m
    eta=expand(N+dr*solved[w]+ds*y+dt*dd)
    assert eta.diff(N)==1/m and not eta.has(q,b,J,L,I,o,r,s,t,p)
    assert expand(R[3].diff(o)+dr*R[3].diff(r)+ds*R[3].diff(s)+dt*R[3].diff(t)-eta)==0
    # Row 7 remains nonzero even at h=0, eta=0, m=1/2.
    half.update({N:Rational(-447,4), q:Rational(-38981,4), b:Rational(380691,8)})
    assert all(expand(row.xreplace(half))==0 for row in (eta,R[9],R[8]))
    assert expand(R[7].xreplace(half))==Rational(465113,2)
    axis={m:1,K:-2*A,y:3*A**2-B-M}
    assert not R[9].subs(axis).has(p) and R[9].subs(axis).subs(a,0)!=0
    assert expand(R[7].diff(J).subs({m:1,K:-2*A})+2*(B+M+y-3*A**2))==0
    assert expand(solved[w].subs({m:0,K:-2*A,y:0})-(16*A**3-6*A*M-7*A*a-N))==0
    print("Top odd ray: slopes and exceptional fibres at 0, 1/2, 1 verified.")


def degree():
    num=[1]+[0]*5
    for k in (6,7,8,10,11,12,13,14):
        for i in range(5,0,-1):
            num[i]+=k*num[i-1]
    for k in (1,1,3,5):
        for i in range(1,6):
            num[i]-=k*num[i-1]
    assert num==[1,71,2099,33031,290103,1312155]
    from math import prod, factorial
    weights=(1,2,3,4,1,2,3,4,5,6,2,4,5,6,8,9,10,12,14,15,16)
    assert prod(weights)==120394874880000
    assert num[5]*factorial(16)//prod(weights)==228032
    print("Sliced order:",num[5],"odd.")


if __name__=="__main__":
    check()
    degree()
