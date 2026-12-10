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
from sympy import linear_eq_to_matrix, fraction, solve
weights=(2,1,3,2,2,3,3,2,3)
nf=[]
for (name,eq),power in zip(eqs,weights):
 pol=Poly(eq.subs(sub,simultaneous=True),a)
 assert all(pol.nth(j)==0 for j in range(power))
 nf.append(pol.nth(power))
diff=expand(nf[8]-B*nf[5])
ls=[v0,t0,i0,j0,r0,q0]
selected=[1,2,3,4,6,7]
ma,bv=linear_eq_to_matrix([nf[i] for i in selected],ls)
frozen={p0:0,l0:0,F:0,G:0,Z:0}
print('MF876_LINEAR_PIVOT_BASE',factor(ma.subs(frozen).det()),flush=True)
# Left eliminate linear variables from the two rows in question, only solving
# the adjoint instead of computing the nonlinear six-coordinate solution.
rec=ma.inv(method='DM')*bv
rec=[cancel(x) for x in rec]
sol=dict(zip(ls,rec))
print('MF876_LINEAR_RECOVERED',flush=True)
pivot=cancel(nf[0].subs(sol,simultaneous=True))
lin=cancel(pivot.diff(k0)); print('MF876_H19_PIVOT_BASE',factor(lin.subs(frozen)),flush=True); assert cancel(lin.subs(frozen)+6)==0
ans=solve(pivot,k0);assert len(ans)==1
print('MF876_HIGH19_SOLVED_K',flush=True)
res=cancel((diff.subs(sol,simultaneous=True)).subs(k0,ans[0]))
print('MF876_FULL_FREEZE_TARGET_DIFF_REMAINDER',factor(res),flush=True)
assert res==0
