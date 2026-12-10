import pickle
from sympy import Matrix,symbols,expand,factor,cancel,Poly
A,R,P,K,I,J,V,D,W,S,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
F,G=ys[2],ys[5];late={x:0 for n,x in ys.items() if n not in (2,3,5)}
late[K0]=0
delta=-(7*F*U-8*G)/(120*(3*F-8));D0=3*U/8+delta
V0=-P*(96*delta*F-240*delta+7*F*U-8*G)/24
X0={D:D0,A:(F-2)*P,K:P*(U/4-2*delta),V:V0+U*(F-2)*P/8,L:0}
Y={j:expand(z.subs(late,simultaneous=True)) for j,z in H.items()}
for j,z in Y.items():
 val=factor(z.subs(W,0).subs(X0,simultaneous=True))
 print('W=0 and exact freeze shift',j,val==0,flush=True)
 assert val==0
print('exact common W=0 high base at shifted D, any q',flush=True)
# Linear W source after fixing early high-only rows; I,J are still free here, low feedback restores them later.
R0=[Y[j] for j in (17,18,23,15)]
V0=[A,K,V,L]
RR=Matrix([factor(q.diff(W).subs(W,0).subs(X0,simultaneous=True)) for q in R0])

print("Q_FALLS_EXACT_RECENTERED_HIGH_BASE",flush=True)
