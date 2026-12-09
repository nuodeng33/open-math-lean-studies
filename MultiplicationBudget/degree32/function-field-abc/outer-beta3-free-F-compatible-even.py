from pickle import load,dump
from sympy import symbols,Matrix,Rational,expand,factor,cancel,resultant,Poly,gcd
from functools import reduce
ns,lo,hi,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
X={n:symbols(n) for n in ns}
b,r,h,k,J,a,l,i,u,v,F=[X[n] for n in ('b','r','h','k','J0','a','l','i','u','v','F')]
def P(D):
 return expand(sum(Rational(str(c))*reduce(lambda a,b:a*b,(X[n]**int(j) for n,j in zip(ns,e) if j),1) for e,c in D.items()).subs({X['p']:1,X['A']:0,X['U']:0,X['nu']:0}))
L={n:P(D) for n,D in lo.items()};R=P(R10)
M=Matrix([[L[n].coeff(x) for x in (h,k)] for n in (9,5)]);W=factor(M.det())
O=M.adjugate()*Matrix([1-L[9].coeff(J)*J,-L[5].coeff(J)*J])
dk=dict(zip((h,k),(v/W for v in O)))
pre=L['prefix']; U=L[11]-L[11].coeff(u)*pre/3; V=L[3]-L[3].coeff(u)*pre/3
U=expand(U);V=expand(V);A=U.coeff(v);B=V.coeff(v)
Z=factor(B*U.coeff(F)-A*V.coeff(F))
Q=expand(B*U-A*V).subs(F,0)
u0,s0=[cancel(Y.subs(dk)*W) for Y in (Q,L[6])]
RR=cancel(R*W-W)
S=Matrix([[expand(x).coeff(y) for y in (a,l,i)] for x in (s0,RR,u0)])
D=factor(S.det())
print('odd D factor',Z,flush=True)
print('three-even determinant factors',[(Poly(p,b,r,J).degree_list(),m) for p,m in __import__('sympy').factor_list(D)[1]],flush=True)
print('det coeff J degree',Poly(D,J).degree(),flush=True)
dump((str(W),str(Z),str(D)),open('/tmp/mf25-outer-free-F-compatible-even.pkl','wb'))
Y=Matrix([-expand(m).subs({a:0,l:0,i:0}) for m in (s0,RR,u0)])
Veven={}
for idx,x in enumerate((a,l,i)):
 E=S.copy();E[:,idx]=Y
 Veven[str(x)]=expand(E.det())
 print('Cramer',x,Poly(Veven[str(x)],b,r,J).total_degree(),flush=True)
def dct(F):return Poly(F,b,r,J).as_dict()
dump((dct(W),dct(Z),dct(D),{str(n):dct(yn) for n,yn in zip((h,k),O)},{n:dct(yn) for n,yn in Veven.items()}),open('/tmp/mf25-outer-free-F-compatible-even-data.pkl','wb'))
