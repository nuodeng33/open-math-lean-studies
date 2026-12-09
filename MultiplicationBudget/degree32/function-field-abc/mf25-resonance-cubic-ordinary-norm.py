import sympy as S
from pickle import load,dump
f,det,a,b,t1,t0,R0,R1=load(open('/tmp/mf25-resonance-cubic-qt-exact.pkl','rb'))
r,h,k=S.symbols('r h k')
K=S.QQ.algebraic_field(S.CRootOf(f,0))
th=K.unit
assert 3*th**3-6*th**2+9*th-4==K.zero
def cv(x):
 d={}
 for (i,j,m),y in S.Poly(x,h,k,r,domain=S.QQ).terms():
  d[i,j]=d.get((i,j),K.zero)+K.convert(S.QQ.convert(y))*th**m
 return S.Poly.from_dict(d,(h,k),domain=K)
P,Q=map(cv,(R0,R1))
G=cv(det)*cv(a)*cv(t1)
def sat(P,G):
 while P and (W:=P.gcd(G)).total_degree()>0:P=P.exquo(W)
 return P
P,Q=sat(P,G),sat(Q,G)
print('saturation total degrees',P.total_degree(),Q.total_degree(),'gcd',P.gcd(Q).total_degree(),flush=True)
R=P.resultant(Q)
print('exact k norm degree',R.degree(),flush=True)
T=R.factor_list()[1]
print('degree/orders',[(W.degree(),m) for W,m in T],flush=True)
dump((R,T),open('/tmp/mf25-resonance-cubic-ordinary-norm.pkl','wb'))
