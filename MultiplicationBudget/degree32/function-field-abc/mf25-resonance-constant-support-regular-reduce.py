import sympy as S
from pickle import load
L,H=load(open('/tmp/mf25-resonance-constant-support-regular.pkl','rb'))
a,l,i,h,k,q,t,u,v,F,s,tau=S.symbols('a l i h k q t u v F s tau')
sub={l:-k,u:(F-6*a*h)/3,v:3*k*(a-h)-S.Rational(1,4)}
G={n:S.factor(x.subs(sub,simultaneous=True)) for n,x in H.items()}
for j in (23,19):print(j,G[j])
q0=12*k*k
t0=(64*h*q0**3+20*k*q0*q0+q0)/(3*k)
a0=-h-1/(32*q0*q0)
F0=-120*a0*h-3/(4*q0)
s0=-1/(16*q0*q0)-q0/2
Z=S.factor(G[15].subs({q:q0,t:t0,a:a0,F:F0},simultaneous=True))
print('last residual in h,k',Z)
sol=S.solve(Z,h)
print('h solutions',sol)
for v0 in sol:
 z0=S.factor((F0/s0**2).subs(h,v0));print('tau solved',z0)
X=S.symbols('X')
x0=13824*k**6
for h0, coeff in zip(sol,(29,-51)):
 assert S.factor((4*F0*(1+x0)**2-(coeff*x0-30)*s0**2).subs(h,h0))==0
 P=4*tau*(1+X)**2-coeff*X+30
 assert S.discriminant(P,X)==coeff**2-(16*coeff+480)*tau
 assert S.expand((8*tau*X+8*tau-coeff)**2-(coeff**2-(16*coeff+480)*tau)-16*tau*P)==0
 assert P.subs(X,-1)!=0
 print('Verified cleared equation, original-field square identity, and nonzero s guard:', coeff, flush=True)
