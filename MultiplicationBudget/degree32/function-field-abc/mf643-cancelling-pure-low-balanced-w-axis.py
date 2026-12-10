from pathlib import Path
from sympy import *
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
p=Path(__file__).resolve().parent
src=p/'mf579-simultaneous-quad-branch-membership.py'
s=src.read_text()
z=s[:s.index('# t-linear degree2')]
z=z.replace('deg,3)','deg,6)').replace('sum(dr)>3','sum(dr)>6')
z=z.replace('Y[j]:{2:A*U,3:Hh*Z,5:A*Hh*T}.get(j,0)','Y[j]:0')
z=z.replace('y2,y3,y5=ar*f2,hr*f3,ar*hr*f5','y2,y3,y5=R.zero,R.zero,R.zero')
z+="\ndef same(a,b): assert expand(a-b)==0\n"
z+=s[s.index('v0=3*K+3*L-18*Pp-2*S0+22*X',s.index('from itertools import combinations')):s.index('lv=-2*Pp')]
z=z.replace('res0=dict.fromkeys((U,Z,T),0)','res0=dict.fromkeys((U,Z,T),0)')
z=z.replace('def ang(f,k):','res0=dict.fromkeys((U,Z,T),0)\ndef ang(f,k):')
__file__=str(src)
exec(compile(z,str(src),'exec'))

e,A0=symbols('e A0')
sub={X:e**2*X,S0:0,Pp:e**2*Pp,L:e**2*L,K:e**2*K,V:e**2*V,q:e**2*q,
 Rr:e*Rr,W:e*W,I:e*(3*Rr+A0),J:e*(3*Rr-A0),Bb:1}
def coeff(f,k):
 return expand(f.subs(sub,simultaneous=True)).coeff(e,k)
def lead(f):
 z=expand(f.subs(sub,simultaneous=True))
 return [(int(k),factor(v)) for (k,),v in sorted(Poly(z,e).terms()) if k<=4][:2]
qq=solve(coeff(Ls[11]-Bb*Gs[23],2),q)[0]
print("early q2",factor(qq),flush=True)
vv=solve(coeff(Gs[23],2).subs(q,qq),V)[0]
print("early v2",factor(vv),flush=True)
sub[q]=e**2*qq
sub[V]=e**2*vv
F=[coeff(Gs[19],4)]+[coeff(Gs[j],3) for j in (17,18,15)]+[coeff(Ls[j],3) for j in (5,6,3)]
for i,f in enumerate(F):
 print("cancel pure low leader row",i,factor(f),flush=True)

assert expand(qq-A0**2/40)==0
assert expand(vv-(A0**2+3*K+3*L-18*Pp+22*X))==0
# If W vanishes, the first high17 equation forces A0=0.  Scale the
# nonzero radial coefficient by R.  All three low rows are linear.
r0={W:0,A0:0,Rr:1}
assert expand(F[1].subs(W,0)-A0**3/20)==0
rl=solve([f.subs(r0) for f in F[4:]],(Pp,K,L),dict=True)
assert len(rl)==1
RR=expand(F[0].subs(r0).subs(rl[0]))
assert expand(RR+Rational(22,3)*(13*X**2+1))==0
print("W=0 radial exact norm: 13 X^2+1",flush=True)

# If W is nonzero, scale it to 1.  Leading high17/18/15 solve for P,K,L.
tl=solve([f.subs(W,1) for f in F[1:4]],(Pp,K,L),dict=True)
assert len(tl)==1
H,C,D,E=[expand(f.subs(W,1).subs(tl[0])) for f in [F[0],*F[4:]]]
assert expand(600*H-(A0**6-15*A0**4-57200*X**2))==0
assert expand(C+D-4*(A0*X-4*Rr**3))==0
assert expand(15*(C-D)-A0*(3*A0**2*Rr+3*A0**2+90*Rr**2+220*X))==0
assert expand(15*(-E/2)-(-A0**4-45*A0**2*Rr+100*A0*X+60*Rr**3))==0
u=Symbol('u')
X0=4*A0**2*u**3
a0=460*u**3-45*u
g0=expand((15*(C-D)/A0).cancel().subs({Rr:A0*u,X:X0},simultaneous=True)/A0**2).cancel()
g1=expand((600*H).subs(X,X0)/A0**4).cancel()
l0=expand(g0.subs(A0,a0));l1=expand(g1.subs(A0,a0))
assert l0==1380*u**4+880*u**3-45*u**2+3
assert expand(l1+5*(140720*u**6+8280*u**4-405*u**2+3))==0
assert gcd(Poly(l0,u,domain='QQ'),Poly(l1,u,domain='QQ')).is_one
print("W=1, A0 nonzero: exact resultant polynomials have gcd one",flush=True)
# In the analytic W-axis patch, A0,r have weight 1 and X weight 2.
def wmin(f,k):
    return sum(c*A0**e[0]*Rr**e[1]*X**e[2] for e,c in Poly(f,A0,Rr,X).terms()
               if e[0]+e[1]+2*e[2]==k)
assert wmin(H,4)==-(15*A0**4+57200*X**2)/600
assert wmin(C+D,3)==4*(A0*X-4*Rr**3)
print("pure W weighted normal and radial sum certified",flush=True)
print("MF25_CANCELLING_PURE_LOW_BALANCED_AND_W_AXIS_643_OK",flush=True)
