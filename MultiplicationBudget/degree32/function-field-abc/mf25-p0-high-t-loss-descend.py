"""Recover the common-q branch of active p0 t17 loss."""
from pathlib import Path
z=Path(__file__).with_name('mf25-p0-high-t-loss-full.py').read_text()
exec(z[:z.index("print('t loss P")])
n,G0,P0,Q0,s0,s1,V0=load(open('/tmp/mf25-p0-high-t-loss-full-23.pkl','rb'))
P,Q,s0,s1,VF=[K.from_dict(x) for x in (P0,Q0,s0,s1,V0)]
F=P.gcd(Q)
assert F.degrees()[3]==1 and F.degrees()[0]==0
q1,q0=c(F,3,1),c(F,3,0)
G0=K.from_dict(G0)
X=ins(VF,2,s0,s1)
Y0=ins(X,3,q0,q1);n,d=-c(Y0,5,0),c(Y0,5,1)
h=n.gcd(d);n,d=n//h,d//h
print('q branch',str(F),'check 19:',ins(ins(V[19],2,s0,s1),3,q0,q1).degrees(),flush=True)
print('guard recovered on q line?',bool(ins(G0,3,q0,q1)),flush=True)
print('tau numerator and denominator',str(n),str(d),flush=True)
J=sat((P//F).resultant(Q//F,'q'),G0)
print('additional q support b factors',[(str(y),e) for y,e in J.factor()[1]],flush=True)
d0=d.to_dict()[(0,)*len(names)]
print('tau normalized',str(n/d0),str(d/d0),flush=True)
L=[sat(c(V[n],2,i),G) for n in (23,19) for i in (0,1)]
N=None
for i,x in enumerate(L):
 R=sat(P.resultant(x,'q'),G)
 if not R:continue
 N=R if N is None else N.gcd(R)
 print('both s pivots lost: b norm gcd',i,N.degrees(),flush=True)
if N:print('both s pivots lost b factors',[(str(f),m) for f,m in N.factor()[1]],flush=True)
