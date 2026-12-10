from pathlib import Path
import json,sys,itertools
from sympy import Poly,symbols
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring
X=symbols('x')
P=23
D=json.loads(Path(sys.argv[1]).read_text())
def gp(C,p):
 out=[C.zero]*(p+1);out[0]=C.one
 return out
def rr(d,cs,bs):
 f=Poly.from_list(cs,X,modulus=23);K=MonogenicFiniteExtension(f)
 r=K.generator
 b=K.convert(sum(v*X**j for j,v in enumerate(bs)))
 from sympy import Rational as Q
 P3=3*X**3-6*X**2+9*X-4
 P6=12*X**6-48*X**5+95*X**4-104*X**3+78*X**2-36*X+7
 B3=-Q(1,2)*X**2+2*X-Q(5,6)
 B6=-Q(12,35)*X**5+Q(6,7)*X**4-Q(10,7)*X**3+Q(29,35)*X**2+Q(18,35)*X-Q(1,5)
 def md(c):
  c=Q(c);return int(c.p)*pow(int(c.q),-1,23)%23
 g,h=(P3,B3) if d==3 else (P6,B6)
 assert f.is_irreducible
 g=Poly(g,X,modulus=23)
 H=Poly.from_dict({k:md(v) for k,v in Poly(h,X).terms()},X,modulus=23)
 assert g.rem(f).is_zero and not g.diff().rem(f).is_zero
 assert H.rem(f)==Poly(sum(v*X**j for j,v in enumerate(bs)),X,modulus=23)
 R,s,q=ring(('s','q'),K)
 S,t0=ring(('s',),K)
 def at(terms,obs,jj):
  ret=R.zero
  for ex,c in terms:
   v=K.convert(c)
   for (x,n) in zip(obs,ex):
    if n:v*=x**n
   ret+=v
  return ret
 def native(terms,obs):
  val=K.zero
  for ex,c in terms:
   v=K.convert(c)
   for x,n in zip(obs,ex):
    if n:v*=x**n
   val+=v
  return val
 def derive(terms,j):
  for ex,c in terms:
   if ex[j]%23:
    v=ex[:];v[j]-=1
    yield v,c*ex[j]%23
 C0=[b,r,K.zero,K.zero,K.zero,K.zero,K.zero]
 assert all(not native(g,C0) for g in D['guards'])
 GR=[[native(derive(g,j),C0) for j in (0,1)]for g in D['guards']]
 assert any(GR[i][0]*GR[j][1]!=GR[i][1]*GR[j][0] for i,j in itertools.combinations(range(3),2))
 print('485 base',d,r.as_expr(),b.as_expr(),'GR',[[str(v.as_expr()) for v in x] for x in GR],flush=True)
 def horiz(infty):
  a,l,i=[R.ground_new(z[0]) if infty else s*z[0]+z[1] for z in GR]
  V=[R.ground_new(b),R.ground_new(r),q,R.zero,l,i,a]
  def ev(terms):
   C=R.zero;T=R.zero
   for vs,w in terms:
    z=R.ground_new(K.convert(w))
    for j,(u,e) in enumerate(zip(V,vs)):
     if e and j!=3:z*=u**e
    if not vs[3]:C+=z
    elif vs[3]==1:T+=z
    else:assert not z
   return (C,T)
  E,F=ev(D['E18']);assert F==3*(2*a+l)
  if not F:
   print('485 t denominator identically vanishes in chart',d,infty)
   return
  mat=[]
  for i,row in enumerate(D['rows']):
   rr=[]
   for z in row:
    A,B=ev(z)
    if i<6:assert not B;rr.append(A)
    else:rr.append(A*F-B*E)
   mat.append(rr)
  def dt(A):
   DP={0:R.one}
   for row in A:
    NP={}
    for j,c in enumerate(row):
     if not c:continue
     for mask,u in DP.items():
      if mask>>j&1:continue
      I=mask|1<<j;w=u*c
      if (mask>>(j+1)).bit_count()%2:w=-w
      NP[I]=NP.get(I,R.zero)+w
    DP={m:w for m,w in NP.items() if w}
   return DP.get((1<<len(A))-1,R.zero)
  ml=[]
  for x,y in itertools.combinations(range(4,8),2):
   ml.append(dt(mat[:4]+[mat[x],mat[y]]))
  print('485 minors bidegrees',d,infty,[z.degrees() for z in ml],flush=True)
  def cq(z,k):
   return S.from_dict({(j,):v for (j,i),v in z.items() if i==k})
  def qres(a,b):
   m,n=a.degree(q),b.degree(q)
   assert m>=0 and n>=0
   A=[cq(a,k) for k in range(m,-1,-1)]
   B=[cq(b,k) for k in range(n,-1,-1)]
   z=S.zero;o=S.one
   M=[[z]*i+A+[z]*(n-1-i) for i in range(n)]+[[z]*i+B+[z]*(m-1-i) for i in range(m)]
   C={0:o}
   for L in M:
    CC={}
    for j,v in enumerate(L):
     if v:
      for mask,w in C.items():
       if mask>>j&1:continue
       b=mask|1<<j;u=w*v
       if (mask>>(j+1)).bit_count()%2:u=-u
       CC[b]=CC.get(b,z)+u
    C={m:v for m,v in CC.items() if v}
   return C.get((1<<(m+n))-1,z)
  assert [v.degree(q) for v in ml]==[2,4,4,4,4,6]
  PP=[]
  for A in ml[1:]:
   P0=qres(ml[0],A);PP.append(P0)
  def cv(A):return [A.get((i,),K.zero) for i in range(A.degree()+1)] if A else []
  GG=[]
  for z in PP:GG=fastgcd(GG,cv(z),K)
  print('485 projective angular q resultant GCD',d,infty,'deg',len(GG)-1,'coeffs',[strz(v) for v in GG],flush=True)
  if infty or d==3:
   assert GG==[K.one]
   return
  sv=K.convert(8 if d==1 else sum(v*X**j for j,v in enumerate([10,3,21,19,9])))
  assert S.from_dict({(j,):v for j,v in enumerate(GG)})==(t0-sv)**6
  assert specialize(F,sv,R) and specialize(a,sv,R)
  # Rebuild all 28 minors, now using all six-row choices, not only four lows.
  Kmat=[[specialize(B,sv,R) for B in row] for row in mat]
  joint=[]
  top=[]
  bound=[0,0,0,0,1,1,3,3]
  for ix in itertools.combinations(range(8),6):
   B=dt([Kmat[j] for j in ix])
   if not B:continue
   wk=B.degree(q)
   if wk==sum(bound[j] for j in ix):top.append(ix)
   joint=fastgcd(joint,[B.get((0,k),K.zero) for k in range(wk+1)],K)
  assert joint==[K.one] and top
  print('488 unique angular specialization: no finite q, unit at q infinity',d,strz(sv),top[0],flush=True)
 for t in [False,True]:horiz(t)
def specialize(B,sv,R):
  w={}
  for (j,k),v in B.items():
   u=(0,k)
   w[u]=w.get(u,R.domain.zero)+v*sv**j
  return R.from_dict({u:v for u,v in w.items() if v})
def strz(v):return [int(a)%23 for a in v.rep.to_list()[::-1]]
def fastgcd(a,b,K):
 while b:
  v=b[-1].inverse();a=list(a)
  while len(a)>=len(b):
   j=len(a)-len(b);c=a[-1]*v
   for i,u in enumerate(b):a[i+j]-=u*c
   while a and not a[-1]:a.pop()
  a,b=b,a
 if not a:return []
 v=a[-1].inverse()
 return [x*v for x in a]
for d,cs,bs in [(1,[1,18],[8]),(3,[1,21,3,14],[3,2,11]),(5,[1,1,11,8,12,11],[20,2,20,3,15])]:
 rr(d,cs,bs)

print('488 MF25_CRITICAL_A1_ALL_THREE_ANGULAR_PACKETS_CLOSED',flush=True)
