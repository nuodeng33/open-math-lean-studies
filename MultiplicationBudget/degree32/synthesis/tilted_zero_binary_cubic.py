"""Exhaust the index-three dyadic singular corner of the tilted angular pencil.

The uniformizer satisfies pi^3=2. All charts preserve the original six
remainders. Finite Taylor calculations are over Laurent polynomial rings
and, in the middle chart, a monic etale quadratic algebra.
"""
from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx
from tilted_zero_binary_fixed import Ring, Chart
from even_axis_binary_lift import true_rows
O,F=true_rows();val,c,b,a,t,e,l,g,s,k=X=O.gens();o=O.constant(1)
D=[t,val,c,b,a,-o,o];K=[O.constant(0)]*16+[o]
for j in reversed(range(11)):
 for i in range(6):K[j+i]-=D[i]*K[j+6]
F.append(K[5])
# use slots v,c,b,e,l,g,s for J,P,B,U,L,G,S ; e=1+U
sub=list(X);sub[0]=a*a+c+val;sub[1]=a*a+a+1+c;sub[2]=1+b;sub[5]=1+e;sub[6]=e+l;sub[7]=e*(a*a+c)+g
R=nmod_mpoly_ctx.get(O.names(),2)
# Mixed coefficients now lie in Z[pi]/(pi^3-2)
Oext=fmpz_mpoly_ctx.get(O.names()+('pi',))
pi=Oext.gen(10)
def ext(z):return Oext.from_dict({m+(0,):v for m,v in z.to_dict().items()})
def nor(f):
 D={}
 for m,c0 in f.to_dict().items():
  e=m[-1];k=m[:-1]+(e%3,);D[k]=D.get(k,0)+int(c0)*(2**(e//3))
 return Oext.from_dict(D)
def first(f):
 f=nor(f); terms=f.to_dict()
 def val(m,c):return 3*((abs(int(c))&-abs(int(c))).bit_length()-1)+m[-1]
 m=min(val(k,c) for k,c in terms.items())
 return m,R.from_dict({k[:-1]:1 for k,c in terms.items() if val(k,c)==m})
base=[nor(ext(g.compose(*sub))) for g in F]

first_shift=list(Oext.gens())
for slot in (0,1,2,5,6,7):first_shift[slot]*=pi
ord0,z0=first(nor(base[10].compose(*first_shift)))
v0,c0,b0,a0,t0,e0,l0,g0,s0,k0=R.gens()
assert ord0==2 and z0==(v0+(a0+1)*b0)**2
x=list(Oext.gens());j,c,b,a,t,z,l,g,s,k,pi=x
x[0]=(a+1)*pi*b+pi**2*j
for i in (1,2,5,6,7):x[i]*=pi
rows=[nor(f.compose(*x)) for f in base]
cuts=[first(f)[1] for f in rows]
assert cuts[0]==b0*b0*(a0**3+a0**2+t0)
assert cuts[1]==b0*(a0*a0+a0*s0+a0+s0*s0+k0)
assert cuts[2]==b0*b0*l0 and cuts[4]==b0*b0*(a0*l0+g0)
assert cuts[10]==b0*(c0*c0+c0*b0+b0*b0*(a0+1))
x=list(Oext.gens());j,u,bb,aa,tt,h,ll,gg,ss,kk,pi=x
x[1]=u*bb
x[3]=u**2+u+1+pi*aa
x[4]=x[3]**3+x[3]**2+pi*tt
x[9]=x[3]**2+x[3]*ss+x[3]+ss**2+pi*kk
x[6]=pi*ll; x[7]=pi*gg
rr=[nor(f.compose(*x)) for f in rows]

def divide_pi(f):
 f=nor(f); v=first(f)[0]; out={}
 for m,c in f.to_dict().items():
  add=(m[-1]-v)//3
  assert add>=0 or int(c)%(2**(-add))==0
  d=int(c)*(2**add) if add>=0 else int(c)//(2**(-add))
  out[m[:-1]+((m[-1]-v)%3,)]=d
 return Oext.from_dict(out)
normalized=[divide_pi(f) for f in rr]
init=[first(f)[1] for f in normalized]
assert init[0]==c0**3*b0**3+b0**3+b0**2*t0+1
assert init[1]==v0*(s0+1)+b0*b0+b0*k0
assert init[2]==b0**2*(b0*e0+l0)
assert init[4]==b0**2*(c0*c0*l0+c0*l0+b0*e0+l0+g0)
back=list(R.gens());back[6]=b0*e0;back[7]=b0*e0*(c0*c0+c0)
assert init[6].compose(*back)==e0
assert init[7].compose(*back)==b0*b0*e0+(s0+1)**2
assert init[10]==v0*v0+v0*b0*b0+c0**8*b0+b0**3*a0+b0
x=list(Oext.gens());x[2]=x[2]*pi
rr=[nor(f.compose(*x)) for f in rows]
x=list(Oext.gens());j,c,b,a,t,z,l,g,s,k,pi=x
cuts=[first(f)[1] for f in rr]
assert cuts[0]==a0**3+a0**2+t0+1 and cuts[2]==l0 and cuts[4]==a0*l0+g0
assert cuts[7]==b0*l0+(s0+1)**2 and cuts[10]==v0*v0+c0*c0*b0+c0
assert cuts[1].subs({8:1})==b0*(a0*a0+1+k0)
x[6]=pi*l;x[7]=pi*g;x[8]=1+pi*s;x[4]=a**3+a*a+1+pi*t;x[9]=a*a+1+pi*k
r2=[nor(f.compose(*x)) for f in rr]

normalized2=[divide_pi(f) for f in r2]
init=[first(f)[1] for f in normalized2]
assert init[0]==v0*v0+v0*c0*c0+c0*a0+b0*b0+t0
assert init[1]==v0*s0+b0*a0*s0+b0*k0+1
assert init[2]==l0 and init[4]==a0*l0+g0
assert init[6].subs({6:0,7:0})==e0
assert init[10]==v0*v0+b0*c0*c0+c0
class RamRing(Ring):
 def __init__(self,bits):
  self.bits=bits;self.r=nmod_mpoly_ctx.get(('U','B','I','J','S','pi','C'),2**bits)
  self.U,self.B,self.I,self.J,self.S,self.pi,self.C=self.r.gens();self.P=self.B
  self.z=self.r.constant(0);self.o=self.r.constant(1)
 def norm(self,f,n):
  d={}
  for m,x in f.to_dict().items():
   eq=m[5]%3
   if eq>=n:continue
   mask=2**((n-eq+2)//3)-1
   c=(int(x)*2**(m[5]//3))&mask
   if not c:continue
   terms=[(m[2],m[3],m[6],c)]
   while terms:
    i,j,z,v=terms.pop()
    if z>=2:
     terms.extend(((i+1,j,z-1,-v),(i+1,j+2,z-2,-v)));continue
    bias=min(m[1],i);key=(m[0],m[1]-bias,i-bias,j,m[4],eq,z)
    d[key]=(d.get(key,0)+v)&mask
  return self.r.from_dict(d)
 def digit(self,f,n):
  c=self.norm(f,n+1);d={}
  for m,x in c.to_dict().items():
   e=m[5];p=(n-e)//3
   assert e==n%3 and (int(x)%(2**p))==0,(m,x,n)
   d[m[:5]+(0,m[6])]=int(x)//2**p
  return self.r.from_dict(d)
 def inverse(self,mat):
  n=len(mat);m=self.det(mat).to_dict();assert len(m)==1,m
  key,val=next(iter(m.items()));aa,bb,jb,*rr=key;assert not aa and not any(rr) and int(val)==1
  return [[self.mul(self.I**bb*self.B**jb,self.det([[mat[i][j] for j in range(n) if j!=c]
                       for i in range(n) if i!=r]),1) for r in range(n)] for c in range(n)]
class Branch(Chart):
 def __init__(self,n,root=None):
  self.K=K=RamRing(n)
  B=K.B;u=K.U;j=K.J;S=K.S;pi=K.pi
  if root=="deep":u=1+K.pi*(B+K.I**3*j*j+K.I*j)+K.pi**2*u;S=K.pi**2*S
  elif root is not None:u=K.pi*u+root;S=K.pi*S
  # j,u,B,a1,t1,h,l,g,s,k1,pi
  self.base=[j,u,B,j*j*K.I**3+j*K.I+(u**8+1)*K.I**2,
             (u**3+1)*B+K.I**2,K.z,K.z,K.z,1+pi*S,B,pi]
  self.use=[0,1,2,4,6,10];self.id=[4,9,6,7,5,3]
  self.fs=normalized
  jac=[self.eval([self.fs[k].derivative(i) for i in self.id],self.base,1) for k in self.use]
  self.M=K.inverse(jac)
 def run(self,n):
  K=self.K;xx=self.base[:]
  for k in range(1,n):
   f=self.eval([self.fs[i] for i in self.use],xx,k+1)
   cor=K.apply(self.M,[K.digit(h,k) for h in f])
   for i,j in zip(self.id,cor):xx[i]+=K.pi**k*j
  v=self.eval(self.fs,xx,n)
  assert all(not v[i] for i in self.use)
  return K,v

class Branch2(Branch):
 def __init__(self,n,root=None):
  self.K=K=RamRing(n)
  B=K.B;a=K.U;j=K.J;S=K.S;pi=K.pi;C=K.C
  if root=="deep":a=1+pi**2*a;S=pi**2*S
  elif root is not None:a=root+pi*a;S=pi*S
  if root==0:j=pi*j;C=K.z
  self.base=[j,C,B,a,j*j+j*C*C+C*a+B*B,K.z,K.z,K.z,S,a*S+(j*S+1)*K.I,pi]
  self.use=[0,1,2,4,6,10];self.id=[4,9,6,7,5,1]
  self.fs=normalized2
  M=[self.eval([self.fs[k].derivative(i) for i in self.id],self.base,1) for k in self.use]
  self.M=K.inverse(M)

# Third valuation window for B
x=list(Oext.gens());x[2]=x[2]*pi
rr=[nor(f.compose(*x)) for f in rows]

x=list(Oext.gens());j,c,b,a,t,z,l,g,s,k,pi=x
x[2]=pi*b;x[1]=j**2+pi*c;x[6]=pi*l;x[7]=pi*g;x[8]=1+pi*s;x[4]=a**3+a*a+1+pi*t
r3=[nor(f.compose(*x)) for f in rr]

normalized3=[divide_pi(f) for f in r3]
init=[first(f)[1] for f in normalized3]
assert init[0]==v0**5+v0*v0*(a0+1)+t0
assert init[2]==l0 and init[4]==a0*l0+g0
assert init[6].subs({6:0,7:0})==e0
assert init[10]==v0**4*(b0+a0+1)+c0
class RamPlain(RamRing):
 def __init__(self,bits):
  self.bits=bits;self.r=nmod_mpoly_ctx.get(('a','b','k','j','s','pi'),2**bits)
  self.U,self.B,self.C,self.J,self.S,self.pi=self.r.gens()
  self.z=self.r.constant(0);self.o=self.r.constant(1)
 def norm(self,f,n):
  D={}
  for m,u in f.to_dict().items():
   j=m[-1]%3
   if j>=n:continue
   mask=2**((n-j+2)//3)-1;v=(int(u)*2**(m[-1]//3))&mask
   if not v:continue
   k=m[:-1]+(j,);D[k]=(D.get(k,0)+v)&mask
  return self.r.from_dict(D)
 def digit(self,f,n):
  d=self.norm(f,n+1).to_dict()
  assert all(m[-1]==n%3 and int(v)%(2**(n//3))==0 for m,v in d.items())
  return self.r.from_dict({m[:-1]+(0,):int(v)//(2**(n//3)) for m,v in d.items()})
 def inverse(self,mat):
  d=self.det(mat);assert d==1,d;n=len(mat)
  return [[self.det([[mat[i][j] for j in range(n) if j!=c] for i in range(n) if i!=r]) for r in range(n)] for c in range(n)]
class Branch3(Branch):
 def __init__(self,n):
  self.K=K=RamPlain(n)
  b=K.B;a=K.U;j=K.J;S=K.S;pi=K.pi;k=K.C
  self.base=[j,j**4*(b+a+1),b,a,j**5+j*j*(a+1),K.z,K.z,K.z,S,k,pi]
  self.use=[0,2,4,6,10];self.id=[4,6,7,5,1]
  self.fs=normalized3
  M=[self.eval([self.fs[k].derivative(i) for i in self.id],self.base,1) for k in self.use]
  self.M=K.inverse(M)

class Branch31(Branch):
 def __init__(self,n,root):
  self.K=K=RamRing(n)
  mu=K.B;pi=K.pi;j=K.J if root else pi*K.J
  a=1+pi**2*K.U if root=="deep" else root+pi*K.U
  S=pi**2*K.S if root=="deep" else pi*K.S
  b=mu-a-1;k=a*a+1+(1+j*S)*K.I
  self.base=[j,j**4*(b+a+1),b,a,j**5+j*j*(a+1),K.z,K.z,K.z,S,k,pi]
  self.use=[0,2,4,6,10,1];self.id=[4,6,7,5,1,9]
  self.fs=normalized3
  M=[self.eval([self.fs[k].derivative(i) for i in self.id],self.base,1) for k in self.use]
  self.M=K.inverse(M)

def checked(instance,precision,entries):
    K,values=instance.run(precision)
    for index,order,expected in entries:
        got=K.digit(values[index],order)
        assert got==K.norm(expected(K),1),(index,order,got)


def main():
    checked(Branch(8),6,[(7,2,lambda k:k.S**2),(3,5,lambda k:k.U**4*(k.U**3+1)**2)])
    checked(Branch(8,0),8,[(3,7,lambda k:k.B**2)])
    checked(Branch(8,1),8,[(7,4,lambda k:k.S**2),
                            (3,7,lambda k:(k.U+k.B+k.I**3*k.J**2+k.I*k.J)**2)])
    checked(Branch(9,"deep"),9,[(3,8,lambda k:k.o)])

    checked(Branch2(8),5,[(7,1,lambda k:k.S**2),
                            (8,4,lambda k:k.U**4*k.I*k.J*k.S+k.U**4*k.I+k.U**4*k.S+
                                             k.U**2*k.I*k.J*k.S+k.U**2*k.I+k.I*k.J**2*k.S**2+
                                             k.I*k.S**2*k.C+k.S),
                            (5,4,lambda k:k.U**4*k.I*(k.J**2+k.C)+
                                      (k.I**3*(k.J**2+k.C)+k.I**2*k.J**4)*k.S+
                                      k.I*(k.J**2+k.C))])
    checked(Branch2(8,0),6,[(3,5,lambda k:k.o)])
    checked(Branch2(8,1),7,[(7,3,lambda k:k.S**2),
                             (8,6,lambda k:k.U**2*k.I+k.I*(k.J**2+k.C)*k.S**2)])
    checked(Branch2(9,"deep"),8,[(7,5,lambda k:k.S**2+1),(9,7,lambda k:k.I*k.S)])

    checked(Branch3(8),5,[(7,1,lambda k:k.S**2),
                           (1,0,lambda k:(k.B+k.U+1)*(k.C+k.U**2+1)+1+k.J*k.S),
                           (8,4,lambda k:k.U**2*(k.U**2+1)*(k.U**2+k.C+1)),
                           (5,4,lambda k:(k.U**4+1)*k.J**4+k.J**8*k.S)])
    checked(Branch31(8,0),6,[(3,5,lambda k:k.o)])
    checked(Branch31(8,1),7,[(7,3,lambda k:k.S**2),(8,6,lambda k:k.U**2*k.I)])
    checked(Branch31(9,"deep"),8,[(7,5,lambda k:k.S**2+1),(9,7,lambda k:k.I*k.S)])
    print("Ramification index three, all three ranges of v(b-1): no odd-degree angular residue.")


if __name__=="__main__":
    main()
