"""Leading exact homogeneous class-two system before its standard order."""
from pathlib import Path
from functools import reduce
from pickle import load
src=Path(__file__).with_name('outer-beta3-exact-high-weights.py').read_text()
exec(src[:src.index('for n,expr in H.items():')])
from sympy import Rational,Matrix
names,lo,hi,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
V={z:symbols(z) for z in names}
def expr(D):
    return expand(sum(Rational(str(c))*reduce(lambda a,z:a*z,(V[n]**int(j) for n,j in zip(names,e) if j),1) for e,c in D.items()))
a,l,i,p,r,b,A=map(V.get,('a','l','i','p','r','b','A'))
data={2:(a,0,1),3:(V['h'],3,0),4:(p,0,0),6:(l,0,1),7:(V['k'],3,0),
      8:(r,0,0),9:(V['v'],3,0),10:(i,0,1),11:(V['J0'],3,0),12:(b,0,0)}
conv={d[j]:v for j,v in data.items()}
conv.update({Y[j]:(symbols(f'Y{j}'),j,0) for j in range(2,13)})
P=Poly(H[18].subs(d[5],D7exact),q,t)
raw=0
for (x,y),Cij in P.terms():
    if not Cij: continue
    for powers,c in Poly(Cij,*conv).terms():
        if not c: continue
        m=sum(conv[z][1]*e for z,e in zip(conv,powers))
        n=sum(conv[z][2]*e for z,e in zip(conv,powers))
        assert m>=0 and m+2*n>=2
        if (m,n)==(0,1):
            for z,e in zip(conv,powers): c*=conv[z][0]**e
            raw+=c*q**x*t**y
linear=expr(hi[18]).subs(A,0)
assert expand(raw-linear)==0
L=[expr(D).subs(A,0) for D in (lo[6],R10)]
M=Matrix([[x.coeff(z) for z in (a,l,i)] for x in L])
assert all(expand(L[j]-(M*Matrix([a,l,i]))[j])==0 for j in range(2))
Hmat=Matrix([[linear.coeff(z) for z in (a,l,i)]])
Q=Matrix([[-64,0,0]]);T=Matrix([[6*p,3,0]])
assert Hmat.applyfunc(lambda x:x.coeff(q,3))==Q
assert Hmat.applyfunc(lambda x:x.coeff(t))==T
assert expand(M.col_join(Hmat).det().subs(p,0)-16*r*(48*b*b*q**3-20*b*q*q*r*r+3*b*r*r*t+36*q**3*r**3-3*q*r**4))==0
assert expand(M[:,1:].det().subs(p,0)+3*r*(4*b*b+3*r**3))==0
assert M.subs({p:0,r:0})==Matrix([[0,0,0],[0,0,2*b]])
print('Raw H18 linear early-even profile and exact homogeneous low rows verified.')
print('Det p0 bounded = 16*r*(48*b^2*q^3-20*b*q^2*r^2+3*b*r^2*t+36*q^3*r^3-3*q*r^4).')
print('p0 Q dominant: 4*b^2+3*r^3=0 for r unit. T dominant: b=0 for r unit.')
