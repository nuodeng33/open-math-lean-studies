from pickle import load,dump
from sympy import symbols,Poly,QQ,groebner,factor_list
from fractions import Fraction
from collections import Counter
import signal
_,L,_=load(open('/tmp/mf25-tropical-br-guard-leading.pkl','rb'));_,U=load(open('/tmp/mf25-tropical-br-ratio2-projection.pkl','rb'))
closed={103,118,119,122,131}|set(load(open('/tmp/mf25-tropical-br-numerator-parity.pkl','rb')))|{i for i,f in U if len(f)==1 and f[0][0]=='6*B + 1'}
class Cut(Exception):pass
def alarm(sig,frm):raise Cut()
signal.signal(signal.SIGALRM,alarm)
X=symbols('x y z');T=symbols('T');out={}
for i,n,w,K,ns,P,v,A in L:
 if i in closed:continue
 xs=X[:n]
 P=sorted(P,key=len)
 F=[Poly.from_dict({e:QQ(c)for e,c in V},*xs,domain=QQ).as_expr()for V in P if len(V)<=40]
 f=T
 for z in xs:f*=z
 S=F+[f-1]
 try:
  signal.alarm(6)
  B=groebner(S,T,*xs,domain=QQ,order='grevlex')
  signal.alarm(6)
  if B.is_zero_dimensional:C=B.fglm('lex')
  else:C=groebner(S,T,*xs,domain=QQ,order='lex')
  V=[p.as_expr()for p in C.polys]
  out[i]=(w,K,[str(p)for p in V])
  print('cell',i,'rays',w,'basis',[(str(p)if len(str(p))<450 else str(len(str(p))))for p in V],flush=True)
 except Cut:print('cell',i,'cap',flush=True)
 finally:signal.alarm(0)
dump(out,open('/tmp/mf25-tropical-br-last-cell-decomposition.pkl','wb'))
