from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-bounded-allzero-next.py').read_text())
from sympy import factor, diff
# Build the full-quartic baseline including the known quadratic and cubic odd corrections.
ch=p0(-Q(17,72)*UU*aa**2*x**5)
ct=p0(-Q(11,24)*UU*aa**3*x**3)
qe=p0(0);qo=p0(0); EQ=[]; ER=[]; OR=[]
for k0 in range(6):
 qe,re=divmod((p0(x**32) if k0==0 else -Eq*qe),Dq)
 EQ.append(qe); ER.append(re)
 src=(p0(UU*x**29) if k0==0 else -Eq*qo)-Hq*qe
 if k0>=1:src-=Tq*EQ[k0-1]
 if k0>=2:src-=ch*EQ[k0-2]
 if k0>=3:src-=ct*EQ[k0-3]
 qo,ro=divmod(src,Dq); OR.append(ro)
f5=expand(OR[2].nth(5)-UU*ER[2].nth(8)/4)
f7=expand(OR[3].nth(7)-UU*ER[3].nth(10)/4)
f11=expand(OR[3].nth(11))
f3=expand(OR[3].nth(3)+UU*aa*ER[2].nth(8)/4-UU*(ER[3].nth(6)+2*aa*ER[2].nth(8))/8)
f6=expand(ER[1].nth(6)+2*aa*ER[0].nth(8))
spec0={pp:0,bb:0,ll:0,ii:aa*rr/3}
g5=expand(OR[4].nth(5)-UU*ER[4].nth(8)/4)
g11=expand(OR[5].nth(11))
g3=expand(OR[5].nth(3)+UU*aa*ER[4].nth(8)/4-UU*(ER[5].nth(6)+2*aa*ER[4].nth(8))/8)
Fcomb=expand(f3-Q(13,16)*rr*f11+2*aa*f5)
Gcomb=expand(g3-Q(13,16)*rr*g11+2*aa*g5)
assert Fcomb.subs(spec0)==0
assert expand(f6.subs(spec0))==0
assert expand(f6.diff(ii).subs(spec0)+3*rr**2)==0
assert all(expand(f6.diff(j0).subs(spec0))==0 for j0 in (pp,bb,ll))
der=[factor(Fcomb.diff(j).subs(spec0)) for j in (pp,bb,ll,ii)]
assert der==[-Q(235,72)*UU*aa**3*rr**2,Q(143,54)*UU*aa**3*rr,
             -Q(607,288)*UU*aa**2*rr**2,0]
assert expand(Gcomb.subs(spec0)-Q(167,144)*UU*aa**5*rr**2)==0
zz=symbols('zz')
dl=Q(4,13)*zz-Q(22,39)*aa**2
db=rr*(Q(177,104)*zz-Q(181,208)*aa**2)
assert expand(der[0]*zz+der[1]*rr*Q(177,104)*zz+der[2]*aa*Q(4,13)*zz
              -Q(371,624)*UU*aa**3*rr**2*zz)==0
assert expand(der[0]*zz+der[1]*db+der[2]*aa*dl+Gcomb.subs(spec0)
              -Q(7,11232)*UU*aa**3*rr**2*(71*aa**2+954*zz))==0
# Exact response cancellation after retaining all three equations:
# R3 is the prefix-substituted row, and we do not eliminate v first.
Sres={b:0,p:0,l:0,i:a*r/3,U:0,A:0,F:0,u:-2*a*h}
CF=expand((LL[3]-Q(13,16)*r*LL[11]+2*a*LL[5]).subs(Sres,simultaneous=True))
assert CF==0
# At weight five the R11 frozen source is zero at p=0
# and R5*a cannot contribute: the first frozen mixed term of R5
# needs an E factor. Check the combined R3 frozen source.
AP,AR=divmod(p0(A*x**30),Dq)
TF=p0((F/3-7*A*UU/24)*x**7)
RF=(p0(F*x**27)-Hq*AP-TF*QB0).rem(Dq)
cF=F-2*(F/3-7*A*UU/24)-3*A*UU/4
assert expand(RF.nth(11).subs(pp,0))==0 and RF.nth(5)==0
deltaF=(7*A*UU-8*F)/12
assert expand((RF.nth(3)-cF*RB0.nth(8)-UU*(AR.nth(6)-A*RB0.nth(8))/8
               +rr**3*deltaF/2).subs(pp,0))==0
print('257: low-only exact combination forces the remaining allzero rate split.')
