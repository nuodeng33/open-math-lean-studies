"""The smooth fixed-translation chart for the tilted angular pencil."""
from even_axis_binary_lift import true_rows
from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx
O,fs=true_rows();val,c,b,a,t,e,l,g,s,k=O.gens();orig=O.gens();one=O.constant(1);zero=O.constant(0)
D=[t,val,c,b,a,-one,one];K=[zero]*16+[one]
for j in reversed(range(11)):
 for i in range(6):K[j+i]-=K[j+6]*D[i]
fs.append(K[5])
R=fmpz_mpoly_ctx.get(('C','a','t','e','s','k'));C,A,T,E,S,K=R.gens();O1=R.constant(1)
base=[C+A+1,C,O1,A,T,E,E+1,(E+1)*(C+A+1),S,K]
F=nmod_mpoly_ctx.get(R.names(),2);C,A,T,E,S,K=F.gens();P=C+A*A+A+1
def cv(g):return g.compose(*base,ctx=R)
def red(g):return F.from_dict({k:int(c)%2 for k,c in g.to_dict().items()})
data=[]
for f in fs:
 z=cv(f);assert all(not int(c)%2 for c in z.to_dict().values())
 data.append([red(cv(f.derivative(i))) for i in (2,0,6,7)]+[red(z//2)])
def det(m):
 if len(m)==1:return m[0][0]
 return sum((g*det([row[:k]+row[k+1:] for row in m[1:]]) for k,g in enumerate(m[0]) if g),F.constant(0))
use=[10,0,3,5]

assert det([data[i][:4] for i in use])==P**8
full=[det([data[j] for j in use+[i]]) for i in range(11)]
assert not full[4] and full[6]==P**8*(E+1)
expected=C**2+C*A**2+C*S**2+C*K+A**3*S+A**2*S**2+A**2*S+A**2*K+A**2+A*S**2+A*K+T*S+T+S**2+S+K
g1=full[1]
while g1 and not g1%P:g1//=P
assert g1==expected
assert expected.subs({4:1})==(C+A+K)*P
assert full[7]==P**8*(E*S+S*S+S+1)

from functools import lru_cache
from flint import nmod_mpoly_ctx
from even_axis_binary_lift import true_rows

class Ring:
 def __init__(self,bits=8,names=('A','P','J','T')):
  self.bits=bits;self.r=nmod_mpoly_ctx.get(names,2**bits)
  self.A,self.P,self.I,self.T=self.r.gens()[:4]
  self.z=self.r.constant(0);self.o=self.r.constant(1)
 def norm(self,h,bits):
  d={};mask=(1<<bits)-1
  for mon,x in h.to_dict().items():
   i,j,k=mon[:3]
   v=int(x)&mask
   if not v:continue
   m=min(j,k);key=(i,j-m,k-m)+mon[3:]
   d[key]=(d.get(key,0)+v)&mask
  return self.r.from_dict(d)
 def mul(self,x,y,bits):return self.norm(x*y,bits)
 def div2(self,x,k,n):
  D=x.to_dict(); den=2**k
  assert all(int(v)%den==0 for v in D.values())
  return self.r.from_dict({m:(int(v)//den)%(2**n) for m,v in D.items()})
 def det(self,mat):
  if len(mat)==1:return mat[0][0]
  return self.norm(sum((self.mul(self.det([row[:i]+row[i+1:] for row in mat[1:]]),g,1)
                        for i,g in enumerate(mat[0]) if g),self.z),1)
 def inverse(self,mat):
  n=len(mat)
  D=self.det(mat);dd=D.to_dict();assert len(dd)==1,dd
  mon,value=next(iter(dd.items()));a,p,i=mon[:3];assert not a and not any(mon[3:]) and int(value)==1
  return [[self.mul(self.I**p*self.P**i,
           self.det([[mat[l][m] for m in range(n) if m!=j] for l in range(n) if l!=k]),1)
           for k in range(n)] for j in range(n)]
 def apply(self,M,v):
  return [self.norm(sum((self.mul(x,y,1) for x,y in zip(row,v)),self.z),1) for row in M]

class Chart:
 def __init__(self,bits,one=False):
  self.K=K=Ring(bits);self.bits=bits
  O,fs=true_rows();v,c,b,a,t,e,l,g,s,k=O.gens()
  rem=[O.constant(0)]*16+[O.constant(1)]
  D=[t,v,c,b,a,-O.constant(1),O.constant(1)]
  for j in reversed(range(11)):
   for i in range(6):rem[i+j]-=D[i]*rem[j+6]
  self.fs=fs+[rem[5]];self.use=[10,0,3,5];self.id=[2,0,6,7]
  self.a=K.o if one else K.A;self.c=K.P-self.a**2-self.a-1
  self.params=[K.o,self.c+self.a,K.o]
  base=self.base(self.params)
  mat=[self.eval([self.fs[i].derivative(j) for j in self.id],base,1) for i in self.use]
  self.M=K.inverse(mat)
 def base(self,param):
  e,k,s=param;K=self.K
  return [self.c+self.a+1,self.c,K.o,self.a,K.T,e,e+1,(e+1)*(self.c+self.a+1),s,k]
 def eval(self,eqs,X,n):
  K=self.K
  @lru_cache(None)
  def mon(e):
   if not any(e):return K.o
   i=next(i for i,v in enumerate(e) if v)
   smaller=e[:i]+(e[i]-1,)+e[i+1:]
   return K.mul(mon(smaller),X[i],n)
  out=[]
  for g in eqs:
   d=g.to_dict()
   out.append(K.norm(sum((int(c)*mon(e) for e,c in d.items() if int(c)%(1<<n)),K.z),n))
  return out
 def phi(self,params,n,ids=None):
  K=self.K;base=self.base(params)
  for level in range(1,n):
   d=self.eval([self.fs[i] for i in self.use],base,level+1)
   y=[K.div2(v,level,1) for v in d]
   cor=K.apply(self.M,y)
   for k,v in zip(self.id,cor):base[k]+=v*(2**level)
  f=self.eval([self.fs[i] for i in (range(11) if ids is None else ids)],base,n)
  return f
 def psi(self,param,n):
  K=self.K
  f=self.phi(param,n+2,[6,1,4])
  return [K.div2(row,k,n) for row,k in zip(f,(1,1,2))]
 def all(self,n):
  K=self.K
  init=self.params[:];p0=self.psi(init,3)
  assert not any(K.norm(p,1) for p in p0)
  jac=[]
  for j in range(3):
   jj=init[:];jj[j]+=4
   v=self.psi(jj,3)
   jac.append([K.div2(K.norm(a-b,3),2,1) for a,b in zip(v,p0)])
  J=K.inverse(list(map(list,zip(*jac))))

  for i in range(1,n):
   y=[K.div2(v,i,1) for v in self.psi(init,i+1)]
   new=K.apply(J,y)
   for j,z in enumerate(new):init[j]+=2**i*z
  vals=self.phi(init,n)
  assert all(not vals[i] for i in self.use+[6,1,4])
  return self,init,vals


def verify():
    chart,_,general=Chart(8).all(4)
    O=chart.K; a,p,t,j=O.A,O.P,O.T,O.I
    square=(a-1)**2
    cof=(a*a+p,O.o,(a*a+t)*j+a,a*a*(a+1)*j+a)
    idx=(2,7,8,9);weights=(3,2,3,3)
    for i,w,q in zip(idx,weights,cof):
        assert O.div2(general[i],w,1)==O.norm(square*q,1)
    chart,_,fixed=Chart(8,True).all(5)
    O=chart.K;p,t,j=O.P,O.T,O.I
    heads=(p**4+p**3+p,p**3+p*p+1,p**3+p*p+t,
           p**3+p*p*t+p*t+p+j*t+j+t+1)
    for i,w,q in zip(idx,weights,heads):
        assert O.div2(fixed[i],w+1,1)==O.norm(q,1)
    print("The b=1, P-unit physical residues give incompatible necessary rows in every odd ramification.")


if __name__=="__main__":
    verify()
