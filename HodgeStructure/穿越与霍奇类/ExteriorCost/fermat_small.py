"""Exhaust the forced top labels for levels 44,52 and 51. Python 3, no packages."""
from itertools import combinations_with_replacement as cw
from math import gcd
from collections import defaultdict

def meet(m,table,xs,ys):
    # Sum zero first, then apply all the unit equations.
    units=[u for u in range(1,m//2) if gcd(u,m)==1]
    B=defaultdict(list)
    for y in ys:B[-sum(y)%m].append(y)
    tested=0
    for x in xs:
        for y in B.get(sum(x)%m,[]):
            tested+=1
            w=x+y
            if all(sum(a*u%m for a in w)==3*m for u in units):
                raise AssertionError((m,table,w))
    print(m,table,tested)

def at_four(p):
    m=12*p
    def val(a):
        if not a%p:return 0
        t=a*pow(m//4,-1,4)%4
        return (1 if t==1 else -1)*(-1 if a%3 else 1)
    A=[a for a in range(1,m,2) if val(a)==1]
    B=[a for a in range(1,m,2) if val(a)==0]
    first=[a for a in A if a%p==(m//p)%p]
    left=((a,)+b for a in first for b in cw(A,2))
    right=(cw(A,3) if p==13 else (a+(b,) for a in cw(A,2) for b in B))
    meet(m,p,left,right)
at_four(11)
at_four(13)

def at_eight():
    m=24*11
    def val(a):
        if not a%11:return 0
        u=a*pow(m//8,-1,8)%8
        v=(u%4 if u%2 else u//2)
        return (1 if v==1 else -1)*(-1 if a%3 else 1)
    A=[a for a in range(2,m,4) if val(a)==1]
    B=[a for a in range(1,m,2) if val(a)==1]
    first=[a for a in A if a%11==(m//11)%11]
    L=((a,)+b for a in first for b in cw(A,2))
    R=((a,)+b for a in A for b in cw(B,2))
    meet(m,"11-8",L,R)
at_eight()

def at_three():
    m=4*9*5*17
    # v is three times the contribution at the three-label.
    def v(a):
        if not a%17:return 0
        j=(a*pow(m//9,-1,9))%9
        if not j:return 0
        c=(1 if j%3==1 else -1) if j%3 else (3 if j==3 else -3)
        # With a 5-label only t_2=1 can contribute 1 or 1/3.
        if a%5:return c if a%4==2 else None
        return (-2 if a%4==2 else 1)*c
    tab={w:[i for i in range(1,m) if v(i)==w] for w in (6,3,2,1,0)}
    i0=m//2-m//3+m//17
    assert i0 in tab[6]
    for case in ("110","211","222"):
        L=((i0,)+x for x in cw(tab[6],2))
        if case=="110":
            R=(y+(z,) for y in cw(tab[3],2) for z in tab[0] if z%9 in (3,6))
        elif case=="211":
            R=((y,z,a) for y in tab[3] for z in tab[2] for a in tab[1])
        else:
            R=cw(tab[2],3)
        meet(m,case,L,R)
at_three()

def four_terms():
    m=102
    A=[m//2-m//3+6*i for i in range(1,17)]
    U=[u for u in range(1,m) if u%6==1 and u%17]
    L=[(A[0],)+x for x in cw(A,3)]
    for x in L:
        assert len({sum(a*u%m for a in x) for u in U})>1
    B=[x for x in range(1,m) if not x%3 or not x%17]
    meet(m,"200",L,cw(B,2))
four_terms()
