"""Exact leading high/low row syzygies in all early and Y4/Y6/Y7 parameters."""
from pathlib import Path
from sympy import *
from itertools import combinations
from pickle import dump
p=Path(__file__).resolve().parent
src=p/'mf579-simultaneous-quad-branch-membership.py'
s=src.read_text();__file__=str(src)
s=s[:s.index('# t-linear degree2')]
s=s.replace("U,Z,T=symbols('F2 F3 F5')","U,Z,T,F4,F6,F7=symbols('F2 F3 F5 F4 F6 F7')")
s=s.replace('q, W)','q, W,F4,F6,F7)').replace('q,W,X,S0)','q,W,X,S0,F4,F6,F7)')
s=s.replace('3:Hh*Z,5:A*Hh*T','3:Hh*Z,4:F4,5:A*Hh*T,6:A*F6,7:Hh*F7')
s=s.replace("BB,F2,F3,F5'","BB,F2,F3,F5,F4,F6,F7'")
s=s.replace('br,f2,f3,f5=Zz','br,f2,f3,f5,late4,late6,late7=Zz')
s=s.replace('+y5*Xr**27).rem(DR)','+y5*Xr**27+late4*Xr**28+ar*late6*Xr**26+hr*late7*Xr**25).rem(DR)')
s=s.replace('bb,uf,zf,tf),val','bb,uf,zf,tf,latepow,latepow6,latepow7),val')
s=s.replace('ix+iy+sum(dr)>3','ix+iy+sum(dr)+latepow+latepow6+latepow7>3')
s=s.replace('Bb**bb*U**uf*Z**zf*T**tf','Bb**bb*U**uf*Z**zf*T**tf*F4**latepow*F6**latepow6*F7**latepow7')
# With the new variable included, a nonzero linear late freeze in H23/low11 is permitted.
exec(compile(s,str(src),'exec'))
f0={Bb:1}
drop={I:0,J:0,q:0,Rr:0,W:0}
def angf(P,k):
 return expand(homogeneous(P,k).subs(f0).subs(drop))
hel=angf(Gs[23],1)
assert hel.coeff(V)==2
vv=-hel.subs(V,0)/2
combo=expand((homogeneous(Ls[7],2)-(Z-2)*homogeneous(Ls[10],2)-(U-2)*homogeneous(Ls[9],2)-Bb*homogeneous(Gs[19],2)).subs(drop).subs(V,vv))
print("FULL ANGULAR TILT DIF",factor(combo),flush=True)
qop=expand((homogeneous(Ls[11],1)-Bb*homogeneous(Gs[23],1)).subs(q,0))
print("CLEAN Q DIF",factor(qop),flush=True)
assert combo==qop==0
def trunc(a):
 return expand(a)
def prep(P):
 return trunc(P.subs(V,vv).subs(X,1))
jA=-angf(Ls[9],2).subs(V,vv)/2
iA=trunc((angf(Ls[7],2).subs(V,vv)+2*(U-2)*jA)/(2*(2-Z)))
Anew=[]
for n in (17,18,15):
 f=angf(Gs[n],3)+W*homogeneous(Gs[n],2).coeff(W,1).subs(f0).subs(drop)
 Anew.append(prep(f))
Bnew=[]
for n in (5,6,3):
 t=expand(homogeneous(Ls[n],2).subs(f0).subs({I:I+(3-U)*Rr,J:J+(3-Z)*Rr},simultaneous=True))
 tc=sum(c*prod(w**j for w,j in zip((Rr,I,J),ex)) for ex,c in Poly(t,Rr,I,J).terms() if sum(ex)==1)
 Bnew.append(prep(angf(Ls[n],3)+tc.subs({I:iA,J:jA},simultaneous=True)))
orig=[prep(angf(Gs[19],2))]+Anew+Bnew
# Audit the leading model in actual natural weights, not the ordinary-degree truncation.
weights={I:2,J:2,Rr:2,W:2}
def physical(f,k):
 return sum(c*prod(t**i for t,i in zip(vars0,e)) for e,c in Poly(f,*vars0).terms()
            if sum(weights.get(t,1)*j for t,j in zip(vars0,e))==k)
depla={I:iA+(3-U)*Rr,J:jA+(3-Z)*Rr,q:0}
checks=[prep(physical(Gs[19],2).subs(f0).subs(depla,simultaneous=True))]
checks +=[prep(physical(Gs[i],3).subs(f0).subs(depla,simultaneous=True)) for i in (17,18,15)]
checks +=[prep(physical(Ls[i],3).subs(f0).subs(depla,simultaneous=True)) for i in (5,6,3)]
dd=[expand(t-u) for t,u in zip(checks,orig)]
print("physical natural-weight direct support audit",[len(x.as_ordered_terms()) if x else 0 for x in dd],flush=True)
assert not any(dd)
P,S,R=Pp,S0,Rr
FQ=QQ.frac_field(U,Z,T,F4,F6,F7)
F,lf,pf,sf=ring((L,P,S),FQ,order='lex')
def C(z):
    return F.from_dict(Poly(z,L,P,S,domain=FQ).rep.to_dict())
a=C(-orig[0].subs(K,0));b=C(orig[0].coeff(K))
pairs=[]
for j,g in enumerate(orig[1:]):
    y=W if j<3 else R
    g0=Poly(g.subs(y,0),K);g1=Poly(g.coeff(y),K)
    e=max(g0.degree(),g1.degree())
    vv=[sum((C(c)*a**k*b**(e-k) for (k,),c in zz.terms()),F.zero) for zz in (g0,g1)]
    pairs.append(vv)
h=[]
for i,j in [(0,1),(0,2),(3,4),(3,5)]:
    u,v=pairs[i];w,x=pairs[j]
    g=v*w-x*u
    for _ in range(3):
        f,r=g.div([b])
        if r:break
        g=f[0]
    h.append(g)
print('complete early+Y4/Y6/Y7 reduced quadrics',[(len(a),max(map(sum,a.monoms()))) for a in h],flush=True)
aa,bb,cc,dd=h
print('all-parameter first low redundancy',cc==-2*aa,flush=True)
assert cc==-2*aa and dd==2*(aa-bb)
print("exact low rows -2*h0 and 2*(h0-h1)",flush=True)
print("MF25_FULL_EARLY_AND_LATE_4_6_7_ROW_IDENTITY_635_OK",flush=True)
