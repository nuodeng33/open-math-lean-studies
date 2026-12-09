from pickle import load
from sympy import symbols,Matrix,Rational,expand,factor,rem,Poly,resultant,gcd
from flint import fmpq
names,lo,hi,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
S={n:symbols(n) for n in names}
b,r,h,k,J,a,l,i,u,v,F=[S[n] for n in ('b','r','h','k','J0','a','l','i','u','v','F')]
def row(D):
 return expand(sum(Rational(str(c))*__import__('functools').reduce(lambda a,b:a*b,(S[n]**int(k) for n,k in zip(names,e) if k),1) for e,c in D.items()).subs({S['p']:1,S['A']:0,S['U']:0}))
even=[[row(D).coeff(j) for j in (a,l,i)] for D in (lo[6],R10)]
odd=Matrix([[row(lo[n]).coeff(j) for j in (u,v,F)] for n in (11,3,'prefix')])
v6a,v6l,v6i=even[0]; v10i=even[1][2]
assert expand(v6a+v6i-(r-1)*(r**2-2*r-1))==0 and expand(v6l-(6*(1-r)*b+9*r*r-8*r+1))==0
assert v6l.subs(r,1)==2
assert rem(v6l.subs(b,Rational(5,3)*r),r*r-2*r-1,r)==0
assert rem(v6a.subs(b,Rational(5,3)*r)-(20*r/3+4),r*r-2*r-1,r)==0; assert gcd(20*r+12,r*r-2*r-1).is_number
assert list(odd[2,:])==[3,0,-1]
A1,A2=odd[0,1],odd[1,1];B1=odd[0,2]+odd[0,0]/3;B2=odd[1,2]+odd[1,0]/3
assert expand(A1-(2*b-6*r+4))==0 and expand(3*B1-(3*r-2))==0
assert expand(A2-((6-4*r)*b+3*r*r-4*r+1))==0 and expand(3*B2-((6*r-5)*b+r**3-6*r*r+5*r-1))==0
assert A2.subs({b:0,r:Rational(2,3)})==Rational(-1,3)
assert A2.subs(b,3*r-2).expand()==-(9*r*r-22*r+11)
assert Poly(9*r*r-22*r+11,r).is_irreducible
assert expand(v6i-(-4*b-3*r*r+6*r-1))==0
assert expand(v10i-(2*b-6*r+4))==0
res=resultant(v6i,v10i,b)
assert res==2*(3*r*r+6*r-7)
assert Poly(3*r*r+6*r-7,r).is_irreducible
print('even block',even)
print('odd block',odd)
assert gcd(rem(odd.det().subs(b,3*r-2),3*r*r+6*r-7,r),3*r*r+6*r-7).is_number
print('i direction quadratic',res,'odd det at i direction',rem(odd.det().subs(b,3*r-2),3*r*r+6*r-7,r))
print('odd determinant factors',factor(odd.det()))
print('i-chart determinant coprime',gcd(rem(odd.det().subs(b,3*r-2),3*r*r+6*r-7,r),3*r*r+6*r-7))
C7=row(lo[7]); C_u,C_v,C_F=[C7.coeff(z) for z in (u,v,F)]
T=C_F+C_u/3
s1=expand(A1*T-C_v*B1);s2=expand(A2*T-C_v*B2)
P8=45*r**8-18*r**7-66*r**6-6*r**5+188*r**4-230*r**3+129*r*r-36*r+4
G=gcd(resultant(odd.det(),s1,b),resultant(odd.det(),s2,b))
assert Poly(G,r).monic()==Poly(P8,r).monic() and Poly(P8,r).is_irreducible
print('F-free s slope simultaneous vanishing forces irreducible degree',Poly(P8,r).degree(),flush=True)
