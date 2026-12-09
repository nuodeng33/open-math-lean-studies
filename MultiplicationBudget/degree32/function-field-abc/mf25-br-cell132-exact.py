from pickle import load
from sympy import symbols, Poly, QQ, groebner, expand
_, data, _=load(open('/tmp/mf25-tropical-br-guard-leading.pkl','rb'))
x,y,z,t=symbols('x y z t')
for target in (132,):
  for i,n,w,K,ns,P,v,A in data:
    if i!=target: continue
    assert n==3
    print('cell',i,w,K,flush=True)
    F=[Poly.from_dict({e:QQ(c) for e,c in V},x,y,z,domain=QQ).as_expr() for V in sorted(P,key=len) if len(V)<=40]
    print('support',[len(f.as_ordered_terms()) for f in F],flush=True)
    if i==132:
      B=groebner(F+[t*x*y*z-1],t,x,y,z,domain=QQ,order='lex')
      assert B.reduce((12*x+1)**2)[1]==0 and B.reduce((192*y-1)**2)[1]==0
      print('132 exact QQ torus identities passed',flush=True)
      continue
