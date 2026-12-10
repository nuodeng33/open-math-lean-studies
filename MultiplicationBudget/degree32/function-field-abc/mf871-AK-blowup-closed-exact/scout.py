from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,low=pickle.load(open('mf824-q-falls-low-D-fixed.pkl','rb'))
F,G=ys[2],ys[5]
late={z:0 for n,z in ys.items() if n not in (2,3,5)}
late[K0]=0
H={n:expand(z.subs(late,simultaneous=True)) for n,z in H.items()}
lo={n:expand(z.subs(late,simultaneous=True)) for n,z in low.items()}
for n in (17,18,15):
 assert Poly(H[n],W).degree()<=1
 H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
a,p0,k0,l0,t0,r0,i0,j0,q0,v0=symbols('a p k l tau rho i j qq v')
sub={A:a,P:a*p0,K:a*k0,L:a*l0,t:a**2*t0,R:a**2*r0,I:a**2*i0,J:a**2*j0,q:a**2*q0,V:a*v0}
eqs=[('H19',H[19]),('H23',H[23]),('H18',H[18]),('L7',lo[7]),('L10-ZL9',lo[10]-Z*lo[9]),
     ('H15+4H17',H[15]+4*H[17]),('L6',lo[6]),('L11-bH23',lo[11]-B*H[23]),('L3+5bH17',lo[3]+5*B*H[17])]
for n,f in eqs:
 ex=expand(f.subs(sub,simultaneous=True))
 pol=Poly(ex,a)
 oo=pol.monoms()[-1][0]
 print('RESCALE',n,oo,factor(pol.nth(oo)),flush=True)
from sympy import Rational
nf=[]
for name,eq in eqs:
 pol=Poly(eq.subs({F:0,G:0,Z:0,D:Rational(2,5),U:1,B:1},simultaneous=True).subs(sub,simultaneous=True),a)
 expected=dict(zip([n for n,_ in eqs],[2,1,3,2,2,3,3,2,3]))[name]
 assert all(pol.nth(j)==0 for j in range(expected))
 nf.append(pol.nth(expected))
xn=(k0,v0,t0,i0,j0,l0,r0,q0)
baseline={x:0 for x in xn};baseline[v0]=Rational(1,5)
bas={**baseline,p0:0}
assert all(z.xreplace(bas)==0 for z in nf)
jac=Matrix(nf[:8]).jacobian(xn).xreplace(bas)
print('MF870_SCALED_CLOSED_PIVOT',jac.det(),flush=True)
inv=jac.inv()
from sympy import linear_eq_to_matrix, fraction, together, groebner
ls=[v0,t0,i0,j0,r0,q0]
selected=[1,2,3,4,6,7]
ma,bv=linear_eq_to_matrix([nf[i] for i in selected],ls)
de=factor(ma.det())
print('MF871_CLOSED_LINEAR_DET',de, 'base',de.xreplace(bas),flush=True)
assert de.xreplace(bas)!=0
sol=dict(zip(ls,map(cancel,ma.inv(method='DM')*bv)))
cs=[factor(cancel(nf[i].subs(sol,simultaneous=True))) for i in [0,5,8]]
for c in cs:print('MF871_CLOSED_RED_FRAC',c,flush=True)
ps=[fraction(x)[0] for x in cs]
if ps[-1]==0:print('MF871_EXACT_ZERO_AFTER_LINEAR',flush=True)
else:
 gg=groebner(ps[:2],k0,l0,p0,order='grevlex')
 rem=gg.reduce(ps[-1])[1]
 print('MF871_CLOSED_REMAINDER',factor(rem),flush=True)
 assert rem==0
