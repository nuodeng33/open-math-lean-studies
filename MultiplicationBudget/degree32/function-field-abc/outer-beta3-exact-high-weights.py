"""Exact raw high-row support and leading eta coefficients at the outer tied pole."""
from sympy import symbols,Poly,expand,factor
q,t=symbols('q t')
d={0:1,1:0}
ds=symbols('d2:13')
d.update({i:x for i,x in enumerate(ds,2)})
ys0=symbols('y2:13')
Y={i:v for i,v in enumerate(ys0,2)};Y.update({0:1,1:0})
C={0:1,1:0};P={0:1,1:0}
def coef(s):
 return expand(sum((x*y*P.get(s-a-b,0) for a,x in d.items() for b,y in C.items() if s-a-b>=0),0))
for s in range(2,13):
 if s in (8,10,11,12):
  if s==8:C[s]=t
  P[s]=Y[s]-coef(s)
 else:
  dd=d[s]-2*q*C.get(s-4,0)
  if s<=7:C[s]=Y[s]-coef(s)-dd
  P[s]=dd
D7exact=(Y[5]-6*d[2]*d[3]+3*d[3]*Y[2]+3*d[2]*Y[3]-2*Y[2]*Y[3])/3
H23=Poly(coef(9),q,t);H15=Poly(coef(17),q,t);H17=Poly(coef(15),q,t)
A1=H23.coeff_monomial(q);B1=H15.coeff_monomial(t*q)
H={n:coef(32-n)-Y.get(32-n,0) for n in (23,19,18,17,15)}
H[15]+=t*H[23]
for n,expr in H.items():
 expr=Poly(expr.subs(d[5],D7exact),q,t)
 want={(1,0),(0,0)} if n in (23,19) else {(3,0),(2,0),(1,0),(0,1),(0,0)}
 assert {mon for mon,c in expr.terms() if c}==want
 print(n,[(mon, len(Poly(c, *ds,*ys0).terms())) for mon,c in expr.terms() if c],flush=True)
# Compare top q/t coefficient by coefficient to the independent eta-truncated generator.
from pickle import load
from sympy import Symbol, Rational
defs,lo,hi,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
vv={z:Symbol(z) for z in defs}
eta=Symbol('eta')
dv={2:('a',2),3:('h',3),4:('p',0),5:('u',5),6:('l',2),7:('k',3),8:('r',0),9:('v',5),10:('i',2),11:('J0',3),12:('b',0)}
yv={2:vv['A'],3:vv['U'],5:vv['F']}
change={d[n]:vv[z]*eta**j for n,(z,j) in dv.items()}
# All omitted frozen coefficients may vary independently subject to O(eta^k).
change.update({Y[n]:yv.get(n,Symbol('scaled_'+str(Y[n])))*eta**n for n in range(2,13)})
def sym(P):
 return sum(Rational(str(c))*__import__('functools').reduce(lambda x,v:x*v,(vv[z]**int(j) for z,j in zip(defs,e) if j),1) for e,c in P.items())
hi={n:sym(F) for n,F in hi.items()}
hi[15]+=t*hi[23]
slot={23:5,19:5,18:2,17:3,15:5}
for n,F in H.items():
 E=Poly(F.subs(d[5],D7exact),q,t); target=Poly(hi[n].subs(vv['u'],(vv['F']-6*vv['a']*vv['h']+3*vv['h']*vv['A']+3*vv['a']*vv['U']-2*vv['A']*vv['U'])/3),q,t)
 fin={}
 for (u,v),coeff in E.terms():
  if not coeff:continue
  # Keep d5 as an exact constrained input: the bounded printed rows also keep u.
  x=Poly(coeff.xreplace(change),eta)
  assert all(k[0]>=slot[n] for k,c in x.terms() if c),(n,u,v)
  assert expand(x.coeff_monomial(eta**slot[n])-target.coeff_monomial(q**u*t**v))==0,(n,u,v)
  fin[u,v]=1
 for mon,c in target.terms():
  if c:assert mon in fin,(n,mon)
 print('uniform first weight identity',n,slot[n],flush=True)
