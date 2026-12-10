import pickle
from flint import fmpq_poly as rp,fmpq,fmpz_mpoly_ctx
from functools import reduce
C=fmpz_mpoly_ctx.get(('r','b','k'))
with open('mf749-wall-bounded-exact-projection.pkl','rb') as f:P,G=pickle.load(f)
with open('mf750-wall-bounded-k-resultants.pkl','rb') as f:T=[C.from_dict(d) for d in pickle.load(f)]
F=next(ff for ff,e in T[1].factor()[1] if ff.degrees()==(11,6,0))
with open('mf758-r29-b1-field.pkl','rb') as f:Q0,B0=pickle.load(f)
Q=rp([fmpq(x) for x in reversed(Q0)])
beta=rp([fmpq(x) for x in reversed(B0)])%Q
zero,one=rp([]),rp([1])
def inv(a):
 g,k,s=a.xgcd(Q)
 assert g.is_constant() and g[0]==1
 return k%Q
def collect(D):
 out={}
 for (i,j,k),c in D.items():out.setdefault(k,{}).setdefault(j,{})[i]=fmpq(str(c))
 return out
def rp1(d):
 return rp([d.get(i,fmpq(0)) for i in range(max(d,default=-1)+1)])%Q
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def dense(d):return trim([rp1(d.get(j,{})) for j in range(max(d,default=-1)+1)])
p0=dense(collect(F.to_dict())[0])
assert len(p0)==7
m0=inv(p0[-1])
F0=[(u*m0)%Q for u in p0]
F5=[zero]*6;F5[5]=one
for j in reversed(range(1,6)):F5[j-1]=(F0[j]+beta*F5[j])%Q
assert (F0[0]+beta*F5[0])%Q==zero
def padd(a,b):
 n=max(len(a),len(b))
 return trim([((a[j] if j<len(a) else zero)+(b[j] if j<len(b) else zero))%Q for j in range(n)])
def pneg(a):return [-z for z in a]
def red(a,M):
 a=a[:]
 while len(a)>=len(M):
  k=len(a)-len(M);z=a.pop()
  if z:
   for i in range(len(M)-1):a[i+k]=(a[i+k]-z*M[i])%Q
  trim(a)
 return a
def pmul(a,b,M):
 if not a or not b:return []
 c=[zero]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%Q
 return red(c,M)
def polyK(D,M):
 q=collect(D)
 return trim([red(dense(q.get(k,{})),M) for k in range(max(q,default=-1)+1)])
def prem(a,b,M):
 while a and len(a)>=len(b):
  sh=len(a)-len(b)
  lc=a[-1]
  new=[pmul(z,b[-1],M) for z in a][:-1]
  for j in range(len(b)-1):
    new[sh+j]=padd(new[sh+j],pneg(pmul(lc,b[j],M)))
  a=trim(new)
 return a
def gcd(a,b,M):
 while b:a,b=b,prem(a,b,M)
 return a
for name,M in [('b linear',[-beta,one]),('b quintic',F5)]:
 print(name,'start exact residue equations',flush=True)
 T=[polyK(D,M) for D in P]
 print(name,'k degrees',list(map(lambda a:len(a)-1,T)),flush=True)
 H=[]
 for row in T:
    H=gcd(H,row,M)
    print(name,'running k gcd degree',len(H)-1,flush=True)
    if len(H)==1:break
 if name=='b linear':
  assert len(H)==1
  continue
 assert len(H)==2
 guard=polyK(G,M)
 print(name,'actual guard k degree',len(guard)-1,flush=True)
 if not guard:
   print(name,'guard identically zero, no points',flush=True)
 elif H:
   rr=prem(guard,H,M)
   assert not rr
   print(name,'actual guard remainder mod k gcd degree',len(rr)-1,flush=True)
 else:
   print(name,'all original P vanish identically, nonzero guard remains',flush=True)
print('MF679_GUARDED_COMMON_LOCUS_NO_ODD',flush=True)
