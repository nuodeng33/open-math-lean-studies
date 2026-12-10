#!/usr/bin/env python3
"""All normalized frozen terms in the last fast-t angular equations."""
from pathlib import Path
from math import prod
from sympy import Poly, Rational, expand, symbols
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

here=Path(__file__).resolve().parent
src=(here/'outer-beta3-exact-high-weights.py').read_text()
exec(src[:src.index('for n,expr in H.items():')])
a,h,k,l,i,j,p,r,b,v,w,lam,kap=symbols('aa hh KK LL II JJ PP RR BB VV WW XX SS')
D={d[2]:a,d[3]:h,d[4]:p,d[6]:a*l,d[7]:h*k,d[8]:r,d[9]:a*h*v,d[10]:a*i,d[11]:h*j,d[12]:b}
Z={nu:symbols('F'+str(nu)) for nu in range(2,13)}
freeze={Y[nu]:(a if nu%4==2 else h if nu%4==3 else a*h if nu%4==1 else 1)*Z[nu] for nu in Z}
main=(p,k,l,v,q)
other=(r,i,j,w)
basis=main+other+tuple(Z.values())
vertices=((0,0),(0,3),(2,3)),((0,0),(2,1),(2,3))
checked=0
for n,g in [(17,(0,1)),(18,(1,0)),(15,(1,1)),(23,(1,1)),(19,(1,1))]:
    E=Poly(H[n].subs(d[5],D7exact).subs(D).subs(freeze),t)
    B=E.nth(0) if n in (23,19) else E.nth(1)+w*E.nth(0)
    B=Poly(B,a,h,*basis)
    small=0
    for (ix,iy,*idx),co in B.terms():
        alpha=idx[9:]
        assert iy>=g[1] and (iy-g[1])%2==0
        iy=(iy-g[1])//2
        ix=ix-g[0]+iy
        assert ix>=0 and ix%2==0
        ix//=2
        ms=ix+iy+sum(idx[:5])
        if not sum(alpha):
            assert ms>0,(n,idx)
            if n==19:
                assert not any(idx[5:9]) and ms>=2
            elif ms==1 and not any(idx[5:8]):
                assert idx[8]==0,(n,idx) # same linear form even when 1/t is a unit
            continue
        target=2 if n==19 else 1
        if ms>=target:continue
        for side,verts in enumerate(vertices):
            test=[]
            for e,sigma in verts:
                fv=sum(c*(nu-(e if nu%4==2 else sigma if nu%4==3 else e+sigma if nu%4==1 else 0))
                       for nu,c in zip(Z,alpha))
                S=2*e if side==0 else 2*sigma-e
                test.append(fv-(target-ms)*S)
            # The two triangles share the {first,last} edge, included in the chart.
            assert min(test)>=0 and max(test[0],test[-1])>0,(n,side,idx,test)
        small+=1
    checked+=small
    print('original high',n,'frozen low-main-degree terms strictly later on both polygons and common edge:',small,flush=True)
assert checked>0

R,*z=ring('aa,hh,LL,KK,II,JJ,VV,PP,RR,BB,AA,UU,FF',QQ)
ar,hr,lr,kr,ir,jr,vr,pr,rr,br,Ar,Ur,Fr=z
B,x=ring('x',R)
d5=ar*hr*(Fr/3-2+Ar+Ur-2*Ar*Ur/3)
divisor=x**12+ar*x**10+hr*x**9+pr*x**8+d5*x**7+ar*lr*x**6+hr*kr*x**5+rr*x**4+ar*hr*vr*x**3+ar*ir*x**2+hr*jr*x+br
rem=(x**32+ar*Ar*x**30+hr*Ur*x**29+ar*hr*Fr*x**27).rem(divisor)
A,U,F=symbols('AA UU FF')
Zb=(l,k,i,j,v,p,r,b,A,U,F)
principal=(l,k,v,p,lam,kap)
Ip=i+(A-3)*r
Jp=j+(U-3)*r
base={7:2*b*((U-2)*Ip+(A-2)*Jp),9:2*b*Jp,10:2*b*Ip,11:2*Ip*Jp}
lin11=2*b*v-6*b*k-6*b*l+36*b*p+4*b*kap-44*b*lam
for n,g in [(11,(1,1)),(7,(1,1)),(9,(0,1)),(10,(1,0))]:
    out=[]
    for entry,co in rem.get((n,),R.zero).items():
        ix,iy,*m=entry
        assert iy>=g[1] and (iy-g[1])%2==0
        iy=(iy-g[1])//2
        ix=ix-g[0]+iy
        assert ix>=0 and ix%2==0
        out.append(Rational(str(co))*lam**(ix//2)*kap**iy*prod(z**v for z,v in zip(Zb,m)))
    z=expand(sum(out))
    assert expand(z.subs({u:0 for u in principal},simultaneous=True)-base[n])==0
    head=Poly(z.subs({i:0,j:0,r:0,A:0,U:0,F:0}),*principal)
    lin=sum(c*prod(u**k for u,k in zip(principal,idx))
            for idx,c in head.terms() if sum(idx)==1)
    assert expand(lin-(lin11 if n==11 else 0))==0
    print('exact low shifted baseline',n,base[n],flush=True)
print('MF25_B_ONLY_FAST_T_ALL_ANGULAR_ORDERS_OK',flush=True)
