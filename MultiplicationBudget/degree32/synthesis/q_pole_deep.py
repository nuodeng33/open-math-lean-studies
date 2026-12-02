"""Symbolic degree-seven and transverse-slope certificates for the q³ transition."""
from fractions import Fraction as Q
from math import prod
from flint import fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(tuple("A B k l s c2 c1 mu T6 T5 T4 T3 T2 T1 T0 w2 w3 w4 w5 q".split()))
A,B,k,l,s,c2,c1,mu,t6,t5,t4,t3,t2,t1,t0,w2,w3,w4,w5,q=C.gens()
def P(a): return a if type(a)==type(q) else C.constant(a)
one,zero=P(1),P(0)
def at(f,i):return f[i] if i<len(f) else zero
def add(*f):return [sum((at(p,i) for p in f),zero) for i in range(max(map(len,f)))]
def scale(a,f):return [a*v for v in f]
def mul(f,g):return [sum((f[i]*g[j-i] for i in range(len(f)) if 0<=j-i<len(g)),zero) for j in range(len(f)+len(g)-1)]
def divide(f,g):
 n=max(0,len(f)-len(g)+1);out=[zero]*n;r=f[:]
 for i in reversed(range(n)):
  a=r.pop();out[i]=a
  if a:
   for j in range(len(g)-1):r[i+j]-=a*g[j]
 return out,r
chi=A*l+B*k-2*k*l;K=2*k-A;L=2*l-B
c=[zero,c1,c2,chi,s,B,A,zero,one]
quart=[mu,l,k,zero,one]
W=add(mul(c,quart),[t0,t1,t2,t3,t4,t5,t6])
H,R=divide(mul(c,c),W)
extra=[w5,w4,w3,w2,zero]+W
Y=mul(c,mul(extra,extra))[10:]
D=add(W,scale(q,c),scale(q*q/2,H));V,J=divide(divide(Y,D)[0],D)
def pi(f,i): return at(f,i) - at(f,8)*at(V,i)
z=J[9]/2
by=(J[7]-A*J[9])/2
# by=B*y, no division
s6= (-B*pi(J,6)+2*by*(V[4]-A*A)+2*B*z*V[5])
s5= (-B*pi(J,5)+2*by*(V[3]-B*A)+2*B*z*V[4])
def cf(f,i):return C.from_dict({tuple(e[:-1])+(0,):c for e,c in f.to_dict().items() if e[-1]==i})

H2,H3=R[10],R[9]
n=t3-k*t5-l*t6
sig2=-(n+K*t5+L*t6)
Z=t5*by-B*t6*z+B*q*(t5*H2-t6*H3)/2
s3=-B*pi(J,3)+2*by*(V[1]-A*chi)+2*B*z*V[2]
Phi=sig2*(q*z+w3+q*q*H3/2)+t5*(w5+k*w3+l*w2-q*q*n/2)
f=t5*s6-t6*s5+5*q*Z
g=t5*s3-t3*s5+5*B*Phi-5*(L-l)*q*Z
assert f.degrees()[-1]<=2 and g.degrees()[-1]<=2
assert (J[7]-A*J[9]-B*J[10]-2*q*n).degrees()[-1]<=0
d6=A*k*k-A*mu-B*l-k**3-k*s+2*k*mu+l*l+c2
d5=A*k*l-B*mu-k*k*l-l*s+2*l*mu+c1
assert 2*cf(f,2)==B*(t5*d6-t6*d5)+2*t5*n
aa,bb,kk,ll,ss,c1val,m=1,2,4,3,2,-2,1
K6,L5=2*kk-aa,2*ll-bb
T5=2; T6=Q(K6,L5)*T5
nv=-2*K6*T5;T3=nv+kk*T5+ll*T6
vals=[aa,bb,kk,ll,ss,4,c1val,m,T6,T5,3,T3,5,-3,2,1,4,3,-7,0]
def evaluate(poly,vs):
 return sum(Q(int(c.numerator),int(c.denominator))*prod(v**int(i) for v,i in zip(vs,m))
            for m,c in poly.to_dict().items())
assert evaluate(cf(f,2),vals)==0 and evaluate(cf(g,2),vals)==168
print('High and lower identities; at a point of the centre F2=0 and G2=168.')

# The large-angle terms removed by the indicated row combinations.
mon_x=[zero,one]
mon_x2=[zero,zero,one]
M4,Rbase=divide(D,V)
assert (M4[1],M4[2],M4[3],M4[4])==(l,k,0,1)
N=add(mon_x2,[k/2])
def shift_square(w):
    # Coefficient of a² in the remainder for the shifted divisor D+a*w.
    return add(divide(mul(mul(w,w),V),D)[1],
               mul(w,divide(mul(w,J),D)[0]))
lin=shift_square(mon_x)
quad=shift_square(mon_x2)
assert [at(lin,i) for i in (10,9,7)]==[1,0,B]
assert [at(quad,i) for i in (10,9,7)]==[-k,-l,-A*l-B*k]
assert [cf(pi(quad,i),1) for i in (6,5,3)]==[2*k,2*l,2*(k*B+l*A-2*k*l)]
shift=shift_square(N)
assert all(pi(shift,i)==pi(add(scale(-1,Rbase),scale(-l,mul(mon_x,V)),
                               scale(at(J,11),[zero,zero,zero,one])),i)
           for i in (10,9,7,6,5,3))
assert [pi(mul(M4,mon_x2),i) for i in (6,5,3)]==[1,0,l]
print("Quadratic columns and the constant-shift identity at six actual residual slots.")

C=fmpq_mpoly_ctx.get(tuple('x y D E gamma P4 P6 P7 P8 P9'.split()))
X,I,D,E,g,P4,P6,P7,P8,P9=C.gens();one=C.constant(1);z=C.constant(0)
def red(f):
 if isinstance(f,int):return C.constant(f)
 dd={}
 for e,c in f.to_dict().items():
  v=e[0]-e[1];ee=(max(v,0),max(-v,0))+tuple(e[2:]);dd[ee]=c+dd.get(ee,0)
 return C.from_dict(dd)
A=(D+X)/4;B=(E+g*I)/4
k=(D-3*A)/2;l=(E-3*B)/2
chi=red(A*l+B*k-2*k*l)
Y=[one,z,D,E,P4,(7*D*E-15*g)/8,P6,P7,P8,P9]
C0={2:A,3:B,5:chi}
W=[one];tau=[one];yy=[one]
for j in range(1,10):
 yy.append(red(Y[j]-sum((c*yy[j-i]for i,c in C0.items() if i<=j),z)))
 W.append(red((yy[j]-sum((W[i]*W[j-i] for i in range(1,j)),z))/2))
 tau.append(red(W[j]-sum((c*tau[j-i]for i,c in C0.items() if i<=j),z)))
n=red(tau[9]+(A-k)*tau[7]+(B-l)*tau[6])
mu=tau[4];c2=2*tau[6]/3;c1=2*tau[7]/3
d6=red(A*k*k-A*mu-B*l-k**3+2*k*mu+l*l+c2)
d5=red(A*k*l-B*mu-k*k*l+2*l*mu+c1)
p=red(B*(g*d6-X**2*d5)+2*g*n)
def coeff(f,j):
 return C.from_dict({(0,0)+e[2:]:c for e,c in f.to_dict().items() if e[0]-e[1]==j})
degs=sorted({e[0]-e[1] for e in p.to_dict()})
assert degs==list(range(-3,5))
assert coeff(p,-3)==5*g**4/32 and coeff(p,4)==5*E**2/512
assert p.derivative(9)==g
print('Laurent degrees -3 to 4, nonzero endpoint coefficients and independent target slope gamma.')
