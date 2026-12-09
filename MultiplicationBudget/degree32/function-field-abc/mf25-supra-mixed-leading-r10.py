from pathlib import Path
from pickle import load
from sympy import Symbol,Rational
from sys import argv
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
if pzero:
 A,_=load(open('/tmp/mf25-supra-mixed-pzero-affine-1.pkl','rb'))
 vals=[]
 for c0,_ in A:
  num,den=c0
  vals.append(K(K.ring.from_dict(num))/K(K.ring.from_dict(den)))
 Q=sum((x*y for x,y in zip(m[1],vals)),K.zero).as_expr()
 for cost in (0,Rational(1,2),Rational(-1,2)):
  print('b',cost,'low coords',[x.as_expr().subs(Symbol('b'),cost) for x in vals],'R10',Q.subs(Symbol('b'),cost),flush=True)
else:
 from sympy import linsolve,symbols
 l,i,v=symbols('l i v')
 d={Symbol('b'):Rational(1,6),Symbol('r'):Rational(1,3)}
 R=(x**27).rem(d0) if False else (x**27).rem(globals()['d'] if False else x**12+x**8+C(r)*x**4+C(b))
 forcing=[K.zero,coef(R,11),coef(R,7),coef(R,3)-C8]
 def spec(x):return x.as_expr().subs(d)
 V=[0,l,i,Rational(2,5),v]
 eq=[sum((spec(y)*a for y,a in zip(m[j],V)))+spec(z) for j,z in zip((0,2,3,4),forcing)]
 print('p1 rational center low direction',linsolve(eq,(l,i,v)),flush=True)
 print('p1 rational center R10',sum(spec(y)*x for y,x in zip(m[1],V)).subs(dict(zip((l,i,v),next(iter(linsolve(eq,(l,i,v))))))),flush=True)
