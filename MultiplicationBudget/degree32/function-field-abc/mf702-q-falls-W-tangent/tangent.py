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

ell=symbols('ellW')
def c(j,x):return factor(Y[j].diff(x).subs(W,0).subs(X0,simultaneous=True))
va=-(RR[1]+c(18,L)*ell)/c(18,A)
vk=-(RR[0]+c(17,L)*ell)/c(17,K)
vv=-(RR[3]+c(15,L)*ell+c(15,A)*va+c(15,K)*vk)/c(15,V)
z=expand(RR[2]+c(23,L)*ell+c(23,A)*va+c(23,K)*vk+c(23,V)*vv)
y0=factor(-z.subs(ell,0)/z.coeff(ell))

sol=[va.subs(ell,y0),vk.subs(ell,y0),vv.subs(ell,y0),y0]
F19=sum(factor(Y[19].diff(u).subs(W,0).subs(X0,simultaneous=True))*v1 for u,v1 in zip((A,K,V,L),sol))
H19=Y[19]
rows=[17,18,23,15]
for j in rows+[19]:
 for u in [I,J]:
  assert cancel(Y[j].diff(u).subs(W,0).subs(X0,simultaneous=True))==0
point={P:0,S:0,R:0,F:0,G:0,I:0,J:0}
M=Matrix([[c(j,u).subs(point,simultaneous=True) for u in [A,K,V,L]] for j in rows])
print("closed high Jacobian",M,factor(M.det()),flush=True)
assert factor(M.det())==-45*U
assert all(cancel(c(j,W)+sum(c(j,u)*a for u,a in zip([A,K,V,L],sol)))==0 for j in rows)
coef=(4*F**4*U-2*F**3*G-24*F**3*U+96*F**2*U+3*F*G-208*F*U+32*G+120*U)/(3*(3*F-8))
assert cancel(c(19,W)+F19-coef*(P-S)*y0)==0
assert coef.subs({F:0,G:0})==-5*U
print("Q_FALLS_EXACT_W_LINEAR_CANCELLATION unit",factor(M.det()),flush=True)
print("W tangent coefficient",coef,flush=True)
print("recentered residual displacement initial form",expand(-40*(3*(P-S)**2+S**2)+240*(P-S)**2),flush=True)
# Exact displacement response at the early closed freeze, with P,q retained.
adj={F:0,G:0}
dmat=Matrix([[c(j,u).subs(adj,simultaneous=True) for u in [A,K,V,L]] for j in rows])
dsrc=Matrix([c(j,D).subs(adj,simultaneous=True) for j in rows])
ds=dmat.inv()*(-dsrc)
ld=cancel(ds[-1]); assert cancel(ld-48*(P-S)/U)==0
hd=cancel((c(19,D)+sum(c(19,u)*a for u,a in zip([A,K,V,L],ds))).subs(adj,simultaneous=True))
assert cancel(hd+40*(3*(P-S)**2+S**2))==0
assert cancel(hd+5*U*(P-S)*ld-40*(3*(P-S)**2-S**2))==0
print("Q_FALLS_RECOMBINED_DISPLACEMENT_RESPONSE",factor(hd+5*U*(P-S)*ld),flush=True)
