from pickle import load
from sympy import *
from itertools import combinations
_,rows,_=load(open('/tmp/mf25-tropical-other-pairs-guard-leading.pkl','rb'))
x,y,z,t=symbols('x y z t')
for i,n,w,K,ns,P,v,A in rows:
 if i not in (18,19,21):continue
 F=[Poly.from_dict({e:QQ(c)for e,c in V},*(x,y,z)[:n],domain=QQ).as_expr()for V in sorted(P,key=len)if len(V)<=40]
 if i in (18,19):
  B=groebner(F+[t*x*y-1],t,x,y,domain=QQ,order='lex')
  assert B.reduce((3*y*y-9*y+8)**2)[1]==0
  assert factor_list(3*y*y-9*y+8)[1]==[(3*y*y-9*y+8,1)]
  print(i,'even original residue from 3r²−9r+8',flush=True);continue
 F=F[:4]
 for f in F:print('21 leading',factor(f),flush=True)
 # Given 21's basis, x=r, y=bJ, z=q/b. Each small leading
 # polynomial is a necessary character restriction.
 p=resultant(F[0],F[1],y);q=resultant(F[1],F[2],y)
 affine=factor(gcd(p,q))
 print('21 common x support',affine,flush=True)
 assert cancel(affine / ((3*x-2)**2*(3*x*x-9*x+8)**4)).is_Rational
 assert factor_list(3*x*x-9*x+8)[1]==[(3*x*x-9*x+8,1)]
 rem=groebner([f.subs(x,Rational(2,3))for f in F]+[t*y*z-1],t,y,z,domain=QQ,order='lex')
 print('21 r=2/3 torus basis',rem,flush=True)
 assert rem.contains(Integer(1))
