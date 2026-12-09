from itertools import permutations
from pickle import load,dump
from sympy import Integer,Matrix,Poly,QQ,ZZ,symbols,groebner,gcd
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp
from flint import fmpq_mpoly_ctx
import signal
class Cut(Exception):pass
def alarm(sig,frm):raise Cut()
signal.signal(signal.SIGALRM,alarm)
_,L,_=load(open('/tmp/mf25-tropical-br-guard-leading.pkl','rb'));_,U=load(open('/tmp/mf25-tropical-br-ratio2-projection.pkl','rb'))
closed={103,118,119,122,131}|{i for i,f in U if len(f)==1 and f[0][0]=='6*B + 1'}
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'));rd=lambda P:K.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
W,D,P,Q=map(rd,(W0,DD,S,N));P=P//W;Q=Q//D
coeff={n:{tuple(map(int,e)):QQ(str(c))for e,c in F.to_dict().items()}for n,F in [('W',W),('P',P),('Q',Q)]}
G=symbols('x y z');T=symbols('T')
out=[]
for i,n,w,K0,ns,P,v,A in L:
 if i in closed:continue
 M=Matrix(w);dm=DomainMatrix.from_Matrix(M,fmt='dense').convert_to(ZZ);d,l,r=smith_normal_decomp(dm);assert d==l*dm*r
 R=r.to_Matrix();ri=R.inv();rg=4-n
 assert R[:,rg:].tolist()==K0
 e=Matrix([sum(A[k][0][j]for k in ('W','P','Q'))for j in range(4)])
 par=[int(x)%2 for x in (ri*e)[:rg]]
 if any(par):print(i,'not even on full weight lattice',par,flush=True);continue
 V=[Poly.from_dict({e:QQ(c)for e,c in p},*G[:n],domain=QQ).as_expr()for p in P]
 X=T
 for z in G[:n]:X*=z
 V.append(X-1)
 if i==126:
  # Here the only remaining residue is 2*b - 3*r monomial B=-1/4.
  B=ri*Matrix([2,-3,0,0]);assert not any(B[:rg])
  left=Integer(4);right=Integer(1)
  for z,b in zip(G,B[rg:]):
   if b>0:left*=z**b
   elif b<0:right*=z**(-b)
  V.append(left+right)
 ok={}
 for k in ('W','P','Q'):
  Z={}
  e0=A[k][0]
  for e in A[k]:
   d=ri*Matrix([a-b for a,b in zip(e,e0)]);assert not any(d[:rg])
   u=tuple(map(int,d[rg:]));Z[u]=Z.get(u,QQ(0))+coeff[k][e]
  Z={e:c for e,c in Z.items()if c}
  m=[min(e[j]for e in Z)for j in range(n)]
  if len(Z)==1:ok[k]=True;continue
  T0=Poly.from_dict({tuple(a-b for a,b in zip(e,m)):v for e,v in Z.items()},*G[:n],domain=QQ).as_expr()
  try:
   signal.alarm(5)
   gb=groebner(V+[T0],*G[:n],T,order='grevlex',domain=QQ)
   ok[k]=gb.contains(Integer(1))
  except Cut:ok[k]=None
  finally:signal.alarm(0)
 print(i,'even exponent; nonvanishing leading',ok,flush=True)
 if all(ok.values()):out.append(i)
dump(out,open('/tmp/mf25-tropical-br-numerator-parity.pkl','wb'))
print('additional exact even cases',out,flush=True)
