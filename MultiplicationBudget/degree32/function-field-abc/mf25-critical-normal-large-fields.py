"""Exact clearing identities and good-reduction bounds in all guard fibers."""
from flint import ctx,fmpq_mpoly_ctx,fmpq_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from pickle import load
ctx.threads=1
p=65537; M=fmpz_mod_poly_ctx(p)
g0,u0,u1,Q,raw=load(open('/tmp/mf25-critical-prefix-project-exact-rows.pkl','rb'))
fac,vr,G=load(open('/tmp/mf25-critical-prefix-factor-first.pkl','rb'))
A=fac[0][0];vs=[A,vr[18],vr[15]]
C=fmpq_mpoly_ctx.get(('b','r','q'))
def D(d):return C.from_dict({k[:3]:v for k,v in d.items()})
def zcoeff(d,e):return {k[:2]:v for k,v in d.items() if k[2]==e}
def sat(a,g):
 while a and (x:=a.gcd(g)).total_degree()>0:a=a//x
 return a
rel=[]
for n in Q:
 fs=load(open(f'/tmp/mf25-critical-normal-Fguard-{n}.pkl','rb'))
 for x,k in fs:
  h=sat(C.from_dict(x),D(g0))
  if h.total_degree() and n in (23,19,15):rel.append(zcoeff(h.to_dict(),0));print("F-clearing verify on f115",n,h.degrees())
qfs=load(open('/tmp/mf25-critical-normal-qguard-15.pkl','rb'))
B=fmpq_mpoly_ctx.get(('b','r'))
qb1=zcoeff(Q[23],1)
assert len(qfs)==1 and qfs[0][1]==1
assert (B.from_dict(qb1)//B.from_dict(qfs[0][0])).total_degree()==0
assert not B.from_dict(qb1)%B.from_dict(qfs[0][0])
for i in (19,18):assert not load(open(f'/tmp/mf25-critical-normal-qguard-{i}.pkl','rb'))
print('q15 alone divides by one q1',flush=True)
def cv(a):return int(a.numerator)*pow(int(a.denominator),-1,p)%p
def mp(r):return M([cv(a) for a in r])
def db(d):return {(i-1,j):i*a for (i,j),a in d.items() if i}
def Gp(Q):
 v={}
 for (i,j),a in Q.items():v.setdefault(i,{})[j]=cv(a)
 return [M([v.get(i,{}).get(j,0) for j in range(max(v.get(i,{}),default=0)+1)]) for i in range(max(v,default=0)+1)]
X=list(map(Gp,vs)); TT=Gp(db(qb1)); extra=list(map(Gp,rel))
QQ=Gp(qb1)
tests=[(1,[0,1],[],2),(3,[-4,9,-6,3],[-5/6,2,-1/2],8),(6,[7,-36,78,-104,95,-48,12],[],8)]
from flint import fmpq
tests=[(1,[0,1],[],2),(3,[-4,9,-6,3],[fmpq(-5,6),2,fmpq(-1,2)],8),(6,[7,-36,78,-104,95,-48,12],[fmpq(-1,5),fmpq(18,35),fmpq(29,35),fmpq(-10,7),fmpq(6,7),fmpq(-12,35)],8)]
for tag,N,d in [('Fzero',115,2),('qzero',144,1)]:
 rr,h,emp,*_=next(x for x in load(open(f'/tmp/mf25-critical-prefix-exceptional-crt-{tag}.pkl','rb')) if len(x[0])-1==N)
 assert not emp and h[1]==[1]
 tests.append((N,rr,[-x for x in h[0]],d))
for n,rr,bb,d in tests:
 ff=mp(rr); assert ff.degree()==n
 for f,e in ff.monic().factor()[1]:
  assert e==1
  E=fq_default_ctx(modulus=f,fq_type='FQ_NMOD')
  S=fq_default_poly_ctx(E)
  def sp(L):return S([E([int(y) for y in x%f]) for x in L])
  b=E([int(y) for y in mp(bb)%f])
  aa,pp,ww=map(sp,X)
  assert aa.degree()==25
  assert aa.gcd(pp).gcd(ww)==S([-b,1])**d
  if n>=100:assert sp(QQ)(b)==E(0)
  if n>=100:assert sp(TT)(b)!=E(0)
  if n==115:assert all(sp(v)(b)!=E(0) for v in extra)
 print('exact rank upper',n,d,'q1 smooth' if n>=100 else '',flush=True)
for n,rr,bb,d in tests[:3]:
 f=fmpq_poly(rr); b=fmpq_poly(bb)
 v={}
 for (i,j),a in G.items():v.setdefault(i,{})[j]=a
 s=fmpq_poly()
 for i in range(max(v),-1,-1):
  z=v.get(i,{})
  s=(s*b+fmpq_poly([z.get(j,0) for j in range(max(z,default=0)+1)]))%f
 assert not s
 print('exact guard zero in small fiber',n,flush=True)
