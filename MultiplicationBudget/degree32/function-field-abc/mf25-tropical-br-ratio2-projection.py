from pickle import load,dump
from sympy import Matrix,Poly,QQ,Integer,symbols,groebner,factor_list
import signal
from collections import Counter
_,R,_=load(open('/tmp/mf25-tropical-br-guard-leading.pkl','rb'))
G=symbols('x y z');T,B=symbols('T B')
class Stop(Exception):pass
def alarm(a,b):raise Stop()
signal.signal(signal.SIGALRM,alarm)
count=Counter();out=[]
for i,n,w,base,ns,P,v,A in R:
 if i==103 or not all(b==2*r for b,r,j,q in w):continue
 M=Matrix(base)
 e=M.gauss_jordan_solve(Matrix([1,-2,0,0]))[0]
 assert all(q.is_Integer for q in e)
 D=[Poly.from_dict({x:QQ(c)for x,c in V},*G[:n],domain=QQ).as_expr()for V in P]
 U=T;v0=B;v1=Integer(1)
 for x,c in zip(G,e):
  U*=x
  if c<0:v0*=x**(-c)
  if c>0:v1*=x**c
 try:
  signal.alarm(5)
  Z=groebner(D+[U-1,v0-v1],T,*G[:n],B,order='lex',domain=QQ)
  F=[Poly(x.as_expr(),B,domain=QQ)for x in Z.polys if x.as_expr().free_symbols<={B}]
  if F:
   a=F[0]
   S=sorted((str(f.as_expr()),m,f.degree()) for f,m in factor_list(a)[1])
   print(i,'B support',S,flush=True);J=tuple((m,p)for m,p,d in S)
   count[J]+=1
   out.append((i,S))
  else:
   print(i,'unconstrained B',flush=True); count['unconstrained']+=1
 except Stop:
  print(i,'time cap',flush=True);count['timeout']+=1
 finally:signal.alarm(0)
 dump((dict(count),out),open('/tmp/mf25-tropical-br-ratio2-projection.pkl','wb'))
print('counts',dict(count),flush=True)
