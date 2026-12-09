from pickle import load
from sympy import symbols,groebner,Poly,QQ,factor_list
R=load(open('/tmp/mf25-tropical-ratio32-A-positive3.pkl','rb'))
i,n,w,L,nm,P,e,A=next(t for t in R if t[0]==30)
x,y,t=symbols('x y t')
g=groebner([Poly.from_dict({e:QQ(c)for e,c in V.items()},x,y,domain=QQ).as_expr() if isinstance(V,dict) else Poly.from_dict({e:QQ(c)for e,c in V},x,y,domain=QQ).as_expr()for V in P]+[t*x*y-1],t,x,y,domain=QQ,order='lex')
print('basis',list(g),flush=True)
