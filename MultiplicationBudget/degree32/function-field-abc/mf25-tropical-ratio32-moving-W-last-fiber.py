from pickle import load
from sympy import symbols,Poly,QQ,groebner,factor_list
_,R,_=load(open('/tmp/mf25-tropical-ratio32-moving-W-intrinsic.pkl','rb'))
assert len(R)==1
i,n,w,L,nm,P,d,A=R[0]
x,y,t=symbols('x y t')
D=[Poly.from_dict({e:QQ(c)for e,c in C},x,y,domain=QQ).as_expr()for C in P]
for Z in [(t,x,y),(t,y,x)]:
 G=groebner(D+[t*x*y-1],*Z,domain=QQ,order='lex')
 print('basis len',len(G.polys),'zero-dimensional',G.is_zero_dimensional,flush=True)
 for g in G.polys:
  if len(g.as_expr().free_symbols)==1:
   print('single invariant poly',g.as_expr(),factor_list(g.as_expr()),flush=True)
 for g in G.polys:print(g.as_expr(),flush=True)
