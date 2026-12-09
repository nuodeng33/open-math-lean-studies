from pickle import load
from sympy import symbols,groebner,QQ,expand,Rational
from functools import reduce
ns,lo,hi,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
v={n:symbols(n) for n in ns}
b,r,p,A,U,nu=[v[n] for n in ('b','r','p','A','U','nu')]
h,k,J,a,l,i,u,w,F,q,t=[v[n] for n in ('h','k','J0','a','l','i','u','v','F','q','t')]
s=symbols('s')
def P(row):
 return expand(sum(Rational(str(c))*reduce(lambda x,y:x*y,(v[n]**int(j) for n,j in zip(ns,e) if j),1) for e,c in row.items()).subs({b:1,r:0,p:0,A:0,U:0,nu:0}))
L={n:P(F) for n,F in lo.items()};R=P(R10)
print('R10',R,'low',L,flush=True)
print('high',{n:P(F) for n,F in hi.items()},flush=True)
Y={n:P(F) for n,F in hi.items()}
S0={i:Rational(1,2),J:Rational(1,2),l:-k,w:3*a*k-3*h*k-Rational(1,4),u:(F-6*a*h)/3}
Y={n:expand(H.subs(S0,simultaneous=True)) for n,H in Y.items()}
Y[15]=expand(Y[15]+t*Y[23])
print('active post low',{n:expand(F) for n,F in Y.items()},flush=True)
print('t pole k zero slopes', {n:F.subs(k,0).coeff(t) for n,F in Y.items() if n in (17,18,15)},flush=True)
Z0={i:0,J:0,w:3*a*k+3*h*l,u:(F-6*a*h)/3}
Z={n:expand(P(row).subs(Z0,simultaneous=True)) for n,row in hi.items()}
Z[15]=expand(Z[15]+t*Z[23])
print('inactive post low',Z,flush=True)
assert R==2*i and L[9]==2*J and expand(L[3])==-4*J*l-4*i*k
assert Y[19]==6*k*k-q/2
assert Y[17].coeff(t)==3*k and Y[15].subs(k,0).coeff(t)==-Rational(3,4)
assert Z[23]==expand((-2*F/3-80*a*h)*q) and Z[19]==-6*k*l
assert Z[17].coeff(q,3)==-64*h and Z[18].coeff(q,3)==-64*a
assert Z[17].coeff(t)==3*k and Z[18].coeff(t)==3*l
print('Exact b-only first-layer rate tests verified.',flush=True)
