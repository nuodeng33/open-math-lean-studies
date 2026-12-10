#!/usr/bin/env python3
"""Exact frozen absorption on both bounded alternating leading supports."""
from pathlib import Path
from math import prod
from sympy import Poly, expand, symbols, Rational
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
src=Path(__file__).with_name('mf531-bounded-b-only-alternating-leading-amplitudes.py').read_text()
exec(src[:src.index("M=highjets('k')")])

F={j:symbols('F'+str(j)) for j in range(2,13)}
U,W,Z=(F[j] for j in (2,3,5))
early=(U,W,Z)
higher=(4,6,7,8,9,10,11,12)
lb={4:4,6:4,7:4,8:8,9:4,10:8,11:8,12:12}
freeze={Y[j]:(A if j%4==2 else B if j%4==3 else A*B if j%4==1 else 1)*F[j] for j in F}

def fullhigh(kind):
    a,h,l,k=(A,C*B,A*L,B) if kind=='k' else (C*A,B,A,B*K)
    vshift=U if kind=='k' else W
    subst={d[2]:a,d[3]:h,d[4]:P,d[6]:l,d[7]:k,d[8]:R,d[9]:A*B*(3-vshift+V),
           d[10]:A*I,d[11]:B*J,d[12]:E}
    out={}
    for n,deg in [(17,(0,1)),(18,(1,0)),(23,(1,1)),(19,(1,1)),(15,(1,1))]:
        z=Poly(H[n].subs(d[5],D7exact).subs(subst).subs(freeze),
               A,B,*principal[:-2],*F.values())
        val=0; highbase=0
        for (ex,ey,*idx),co in z.terms():
            ix,iy=convert(ex,ey,deg)
            drift,fr=idx[:9],idx[9:]
            ord_main=ix+iy+sum(drift)
            weight=sum(lb[j]*v for j,v in zip(F,fr) if j in lb)
            if weight:
                # With a principal factor the bound is 4+z>2z (z<4).
                # Without one, the three high pivot rows require order >=8.
                if ord_main==0:
                    assert weight>=(8 if n in (17,18,15) else 4),(kind,n,idx)
                    highbase+=1
                continue
            if ord_main<=2:
                val+=co*X**ix*S**iy*prod(z**j for z,j in zip(principal[:-2],drift))*prod(z**j for z,j in zip(F.values(),fr))
        out[n]=expand(val)
        print(kind,'high',n,'pure higher-frozen monomials certified',highbase,flush=True)
    return out

def fulllow(kind):
    Q,*z=ring('a,b,c,p,r,l,k,i,j,v,E,A0,U0,F0',QQ)
    a,h,c,p,r,l,k,i,j,v,b,a0,u0,f0=z
    aa,hh,ll,kk=(a,c*h,a*l,h) if kind=='k' else (c*a,h,a,h*k)
    vx=a*h*(3-(a0 if kind=='k' else u0)+v)
    y2,y3,y5=a*a0,h*u0,a*h*f0
    d5=(y5-6*aa*hh+3*hh*y2+3*aa*y3-2*y2*y3)/3
    c5=6*aa*hh-2*aa*y3-2*hh*y2-2*d5+y5
    R0,x=ring('x',Q)
    D=x**12+aa*x**10+hh*x**9+p*x**8+d5*x**7+ll*x**6+kk*x**5+r*x**4+vx*x**3+a*i*x**2+h*j*x+b
    rem=(x**32+y2*x**30+y3*x**29+y5*x**27).rem(D)
    out={}
    for n,deg,corr in [(5,(0,1),2*hh-y3),(6,(1,0),2*aa-y2),(11,(1,1),0),(7,(1,1),0),(3,(1,1),-c5)]:
        z=rem.get((n,),Q.zero)+corr*rem.get((8,),Q.zero)
        v1=0
        for (ex,ey,ec,*mid,eb,ea,eu,ef),co in z.items():
            ix,iy=convert(ex,ey,deg)
            if ix+iy+sum(mid)>1:continue
            v1+=Rational(str(co))*C**ec*E**eb*X**ix*S**iy*U**ea*W**eu*Z**ef*prod(z**v for z,v in zip((P,R,L,K,I,J,V),mid))
        out[n]=expand(v1)
    return out

for kind in ('k','l'):
    h=fullhigh(kind);g=fulllow(kind)
    assert all(homogeneous(z,0)==0 for z in list(h.values())+list(g.values()))
    # Removing the scaled early-frozen targets must recover exactly 531's jets.
    refh,refl=highjets(kind),lowjets(kind)
    for n in h:same(h[n].subs(dict.fromkeys(early,0)),refh[n])
    for n in g:same(lin(g[n]).subs(dict.fromkeys(early,0)),lin(refl[n]))
    if kind=='k':
        same(lin(h[17]),3*t)
        same(lin(h[18]),-3*S)
        same(lin(h[15]-(4-U)*h[17]),(3*W-12*C)*S)
    else:
        a17=6*W-15
        a18=6*U-15*C
        a15=4*U*W-6*U-6*W*C+Z
        same(lin(h[17]),a17*X)
        same(lin(h[18]),a18*X+3*t)
        same(lin(h[15]),a15*X+(12-3*W)*t)
        same(lin(a17*(h[15]-(4-W)*h[18])+((4-W)*a18-a15)*h[17]),0)
    print(kind,'zero translated low/high baselines and exact frozen-dependent cancellation',flush=True)
print('MF25_BOUNDED_ALTERNATING_ALL_FROZEN_532_OK',flush=True)
