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
from sympy import linear_eq_to_matrix, fraction, solve, Rational
weights=(2,1,3,2,2,3,3,2,3)
n0=[];n1=[]
frozen={F:0,G:0,Z:0,D:Rational(2,5),U:1,B:1}
for (name,eq),power in zip(eqs,weights):
 pol=Poly(eq.subs(frozen,simultaneous=True).subs(sub,simultaneous=True),a)
 assert all(pol.nth(j)==0 for j in range(power))
 n0.append(pol.nth(power));n1.append(pol.nth(power+1))
diff0=expand(n0[8]-n0[5]);diff1=expand(n1[8]-n1[5])
ls=[v0,t0,i0,j0,r0,q0]
six=[1,2,3,4,6,7]
ma,bv=linear_eq_to_matrix([n0[i] for i in six],ls)
sol=dict(zip(ls,map(cancel,ma.inv(method='DM')*bv)))
pivot=cancel(n0[0].subs(sol,simultaneous=True))
ans=solve(pivot,k0);assert len(ans)==1
sol={x:cancel(y.subs(k0,ans[0])) for x,y in sol.items()};sol[k0]=ans[0]
at=lambda z:cancel(z.subs(sol,simultaneous=True))
assert at(diff0)==0
es=[0]+six;vs=[k0]+ls
M=Matrix([n0[i] for i in es]).jacobian(vs).applyfunc(at)
at1=Matrix([n1[i] for i in es]).applyfunc(at)
print('MF878_ACTUAL_FIRST_SCALE_PIVOT',factor(M.det()),flush=True)
lhs=Matrix([diff0.diff(x) for x in vs]).applyfunc(at)
v=cancel(at(diff1)-(lhs.T*M.inv(method='DM')*at1)[0])
print('MF878_FIRST_SCALE_CORRECTION',factor(v),flush=True)
assert v==0
h=at(n0[5]); ratio=factor(cancel(v/h))
print('MF878_GRAD_FIRST_DIV_BY_HIGH_COMBO',ratio,flush=True)
