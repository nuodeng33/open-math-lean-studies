from pickle import load,dump
from math import comb
from sympy import symbols,QQ,factor
from fractions import Fraction
from collections import defaultdict
P,G=load(open('/tmp/mf25-tropical-br-exceptional-ray-two-pivots.pkl','rb'))
Q=QQ.frac_field('q');q=Q.gens[0];x=symbols('q')
B0=Q(-1)/6;U0=Q(-592)/189
order=5
def jets(F):
 E={}
 for (i,j,k,l),v in F.items():
  i,j,k,l=map(int,(i,j,k,l))
  if l>order:continue
  c=Q(QQ(str(v)))
  c*=q**k
  for a in range(min(int(i),order-l)+1):
   for b in range(min(int(j),order-l-a)+1):
    e=(a,b,l)
    E[e]=E.get(e,Q.zero)+c*comb(int(i),a)*comb(int(j),b)*B0**(i-a)*U0**(j-b)
 return {e:v for e,v in E.items()if v}
Ts={n:jets(F)for n,F in P.items()};Ts.update({n+' reduced':jets(F)for n,F in G.items()})
Ts['s0 q pivot']=jets({(i,j,0,l):v for (i,j,k,l),v in P['s0'].items()if k==1})
A,B=Ts['s0'],Ts['guard']
a,b,c,d=[T.get(e,Q.zero)for T in (A,B)for e in ((1,0,0),(0,1,0))]
delta=a*d-b*c;assert delta
print("implicit normal determinant",factor(Q.to_sympy(delta)),flush=True)
def mult(X,Y,n):
 D=[Q.zero]*(n+1)
 for i,a in enumerate(X[:n+1]):
  for j,b in enumerate(Y[:n+1-i]):D[i+j]+=a*b
 return D
def ev(E,B,U,n):
 def powers(L):
  P=[[Q.one]]
  for _ in range(n):P.append(mult(P[-1],L,n))
  return P
 X,Y=map(powers,(B,U));R=[Q.zero]*(n+1)
 for (i,j,k),v in E.items():
  if i+j+k>n:continue
  for t,c in enumerate(mult(X[i],Y[j],n-k)):R[t+k]+=v*c
 return R
X=[Q.zero];Y=[Q.zero]
for n in range(1,order+1):
 c0=ev(A,X,Y,n)[n];c1=ev(B,X,Y,n)[n]
 X.append((b*c1-d*c0)/delta);Y.append((c*c0-a*c1)/delta)
 print('lift order',n,'B,U coefficients factored',[factor(Q.to_sympy(T[-1]))for T in (X,Y)],flush=True)
assert not any(ev(A,X,Y,order)) and not any(ev(B,X,Y,order))
for n in ('s0 q pivot','19','18','15','18 reduced'):
 E=ev(Ts[n],X,Y,order)
 z=next((i for i,x in enumerate(E)if x),None)
 print(n,'first order',z, 'coefficient',factor(Q.to_sympy(E[z]))if z is not None else '-',flush=True)
 if z is not None: print(n,'all',[(i,factor(Q.to_sympy(x)))for i,x in enumerate(E)if x],flush=True)
dump({n:[str(v) for v in ev(Uj,X,Y,order)]for n,Uj in Ts.items()},open('/tmp/mf25-tropical-br-exceptional-ray-guard-jets.pkl','wb'))
