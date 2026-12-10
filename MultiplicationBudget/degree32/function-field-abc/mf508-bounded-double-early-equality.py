import sys
from pathlib import Path
from sympy import *
root=Path(sys.argv[1])
S=(root/'outer-beta3-exact-high-weights.py').read_text()
exec(S[:S.index('for n,expr in H.items():')])
z,x,a,l,i,v=symbols('z x a l i v')
W={d[2]:a*z*z,d[3]:z,d[4]:0,d[6]:l*z*z,d[7]:-2*z,d[8]:-12,
   d[9]:v*z**3,d[10]:i*z*z,d[11]:0,d[12]:-12}
W.update({Y[j]:0 for j in range(2,13)})
W[d[5]]=expand(D7exact.xreplace(W))
def at(f,w):
 z0=Poly(expand(f.xreplace(W)),z)
 assert all(k[0]>=w for k,c in z0.terms() if c),(w,z0)
 return z0.nth(w)
Hs=[at(H[n],w) for n,w in [(17,1),(18,2),(23,3),(19,3),(15,3)]]
print('508 high leading',Hs,flush=True)
# Work over the fixed residue quartic, power recurrence modulo z^4.
D=P0=Poly(x**12-12*x**4-12,x)
O=Poly(x**9-2*x**5,x);E=Poly(a*x**10+l*x**6+i*x**2,x)
T=Poly(-2*a*x**7+v*x**3,x)
Q0,R0=divmod(Poly(x**32,x),D)
Q=[Q0];R=[R0]
for j in range(1,4):
 F=-O*Q[j-1]
 if j>=2:F-=E*Q[j-2]
 if j>=3:F-=T*Q[j-3]
 qq,rr=divmod(F,D);Q.append(qq);R.append(rr)
lo6=expand(R[2].nth(6)+2*a*R0.nth(8))
cs3=at(C[5],3)
lo=[lo6,R[3].nth(11),R[3].nth(7),expand(R[3].nth(3)-cs3*R0.nth(8))]
print('508 low leading',lo,flush=True)
G=groebner(Hs+lo,t,q,a,l,i,v,domain=QQ,order='grevlex')
print('508 exact bounded equality basis',list(G),flush=True)

assert list(G)==[1]
