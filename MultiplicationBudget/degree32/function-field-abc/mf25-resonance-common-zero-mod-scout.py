"""Diagnostic only: F=s=0 b/r points in one modular affine pivot chart."""
from flint import ctx,fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from pickle import load
from sys import argv
ctx.threads=1
p=int(argv[1])
D,T,X,G,S=load(open('/tmp/mf25-resonance-one-parameter-common-zero-resultants.pkl','rb'))
M=fmpz_mod_mpoly_ctx.get(('b','r'),p);P=fmpz_mod_poly_ctx(p)
def mp(a):return int(a.numerator)*pow(int(a.denominator),-1,p)%p
def cov(h,k=None):return M.from_dict({i[:2]:mp(v) for i,v in h.items() if k is None or i[2]==k})
A,B,C=[cov(f,0) for f in S]
Q0,Q1=[cov(X[19],j) for j in (0,1)]
L=[cov(G,j) for j in range(max(t[2] for t in G)+1)]
def rpoly(F):
 d=F.to_dict();assert all(i[0]==0 for i in d)
 return P([d.get((0,j),0) for j in range(F.degrees()[1]+1)])
K0=A.gcd(B).gcd(C)
print('common b/r curve support',[(f.degrees(),e) for f,e in K0.factor()[1]],flush=True)
for w,e in K0.factor()[1]:
 u,v=Q1%w,Q0%w
 ans=M.constant(0);m=M.constant(1)
 for h in L[::-1]:
  ans=(ans*(-v)+(h%w)*m)%w;m=(m*u)%w
 print('curve',w.degrees(),'q19 slope unit generically?',bool(u),'forced guard-zero?',not ans,flush=True)
A,B,C=(x//K0 for x in (A,B,C))
h1,h2=A.gcd(B),A.gcd(C)
print('remaining pair gcds',h1.degrees(),h2.degrees(),flush=True)
assert h1.total_degree()==0 and h2.total_degree()==0
N0=rpoly(A.resultant(B,'b'));N1=rpoly(A.resultant(C,'b'));N=N0.gcd(N1)
assert N
print('r norm degrees',N0.degree(),N1.degree(),N.degree(),flush=True)
num=0
for f,e in N.factor()[1]:
 E=fq_default_ctx(modulus=f,fq_type='FQ_NMOD'); U=fq_default_poly_ctx(E)
 def z(F):
  d={}
  for (i,j),x in F.to_dict().items():d.setdefault(i,{})[j]=x
  ans=[]
  for i in range(max(d,default=-1)+1):
   H=d.get(i,{})
   ans.append(E([int(v) for v in P([H.get(j,0) for j in range(max(H,default=-1)+1)])%f]))
  return U(ans)
 H=z(A).gcd(z(B)).gcd(z(C))
 if not H:print('higher-dimensional b fiber',f.degree(),e,flush=True);continue
 if H.degree()==0:continue
 old=H.degree()
 v,u=z(Q0)%H,z(Q1)%H
 for G0 in [u]:
  while (d:=H.gcd(G0)).degree()>0:H=H//d
 d0=H.degree()
 if d0:
  a=U([E(1)]);b=a;c=U([])
  for F in L[::-1]:c=(c*(-v)+z(F)*b)%H;b=(b*u)%H
  while (d:=H.gcd(c)).degree()>0:H=H//d
 num+=f.degree()*sum(z.degree() for z,m in H.factor()[1]) if H.degree()>0 else 0
 print(f.degree(),e,old,d0,H.degree(),flush=True)
print('geometric support in this finite-field diagnostic only',num,flush=True)
