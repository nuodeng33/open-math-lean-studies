from sympy import symbols,Poly,QQ
from pathlib import Path
import sys,json
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path('normalized-residuals-323.json')
b,r=symbols('b r')
D={k:Poly.from_dict({(a,c):QQ(v) for a,c,v in seq},(b,r),domain=QQ) for k,seq in json.loads(p.read_text()).items()}
Z,W=D['z'],D['w']
F=Poly(36*r**3+18*r**2-147*r+71,r,modulus=7)
assert all(F.eval(x)!=0 for x in range(7))
for i,j in [(0,1),(1,0)]:
  x,y=(b,r) if i==0 else (r,b)
  def leading(F):
    d=F.degree(x)
    return Poly.from_dict({(exps[j],):v for exps,v in F.terms() if exps[i]==d},(y,),domain=QQ)
  U,V=leading(Z),leading(W)
  G=U.gcd(V)
  print('324 finite '+str(y)+' at '+str(x)+' infinity',G.degree(),[(str(g.as_expr()),e) for g,e in G.factor_list()[1]])
def total(F):
  d=F.total_degree()
  return Poly.from_dict({(a,):v for (a,c),v in F.terms() if a+c==d},(b,),domain=QQ)
U,V=total(Z),total(W)
G=U.gcd(V)
print('324 projective ordinary b/r',G.degree(),[(str(g.as_expr()),e) for g,e in G.factor_list()[1]],'separate r=0',U.degree()<Z.total_degree() and V.degree()<W.total_degree())
