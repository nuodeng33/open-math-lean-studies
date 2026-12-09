from pathlib import Path
import sys,json,itertools
ns={}
exec(Path(sys.argv[1]).read_text().split('\nP=[]')[0],ns)
F=ns['F']; GCD=ns['GCD']; DD=ns['DD']; sub=ns['sub']; trim=ns['trim']
packet=json.loads(Path(sys.argv[2]).read_bytes())
data=json.loads(Path(sys.argv[3]).read_bytes())
raw=json.loads(Path(sys.argv[4]).read_bytes())
def powers(F,a,N):
 out=[b'\1']
 for _ in range(N):out.append(F.mul(out[-1],a))
 return out
def C(k):return bytes([k%23]).rstrip(b'\0')
def add(F,a,b):return sub(a,F.mul(b,C(-1)))
def via(F,coeff,values):
 N=[max((v[j] for v,c in coeff),default=0) for j in range(len(values))]
 P=[powers(F,a,k) for a,k in zip(values,N)]
 acc=b''
 for v,c in coeff:
  z=C(c)
  for L,k in zip(P,v):
   if k:z=F.mul(z,L[k])
  acc=add(F,acc,z)
 return acc
def rankdet(F,M):
 M=list(map(list,M));n=len(M)
 if not n:return 0,b'\1'
 k=0;D=b'\1'
 for j in range(len(M[0])):
  idx=next((i for i in range(k,n) if M[i][j]),None)
  if idx is None:continue
  if idx!=k:M[k],M[idx]=M[idx],M[k];D=F.mul(D,C(-1))
  u=M[k][j];D=F.mul(D,u);iu=F.inv(u)
  for i in range(k+1,n):
   if not M[i][j]:continue
   h=F.mul(M[i][j],iu)
   for v in range(j+1,len(M[0])):M[i][v]=sub(M[i][v],F.mul(h,M[k][v]))
   M[i][j]=b''
  k+=1
  if k==n:break
 return k,D if n==k==len(M[0]) else b''
def root(F,a):return F.mul(F.mul(a[0],C(-1)),F.inv(a[1]))
def jit(F,fun):
 y,z,w=[fun(C(k)) for k in range(3)]
 A=F.mul(sub(add(F,w,y),F.mul(z,C(2))),C(12))
 B=sub(sub(z,y),A)
 assert fun(C(3))==add(F,y,add(F,F.mul(B,C(3)),F.mul(A,C(9))))
 return trim([y,B,A])
def pol(F,V,q,T):
 P=[list(V) for _ in range(3)]
 out=[]
 for n in range(3):
  P[n][q]=C(n);out.append(via(F,T,P[n]))
 return out
def polval(F,f,b):
 out=b''
 for c in f[::-1]:out=add(F,F.mul(out,b),c)
 return out
def split_b(F,d,n,poly):
 if n==1:return [root(F,poly)]
 if n==2 and d>1:
  c,b,a=poly
  D=sub(F.mul(b,b),F.mul(F.mul(a,c),C(4)))
  assert D
  def powf(x,k):
   y=C(1)
   while k:
    if k&1:y=F.mul(y,x)
    x=F.mul(x,x);k//=2
   return y
  E=powf(D,(23**d+1)//4)
  assert F.mul(E,E)==D
  A=F.inv(F.mul(a,C(2)))
  return [F.mul(sub(E,b),A),F.mul(sub(F.mul(E,C(-1)),b),A)]
 assert d==1
 bs=[C(x) for x in range(23) if not polval(F,poly,C(x))]
 assert len(bs)==n
 return bs
def original(F,V,idx=range(8)):
 return [[via(F,p,V) for p in data['rows'][j]] for j in idx]
nclosed=0
closed=[]
for d,cs,e,n,c in packet:
 F0=F(cs);r=F0.mod(b'\0\1')
 for b in split_b(F0,d,n,[bytes(a) for a in c]):
  tag=(d,cs if d<=9 else cs[:5],list(b) if d==1 else None)
  V=[b,r,b'',b'',b'',b'']
  a,l,i=[via(F0,z,V) for z in data['guards']]
  if not a:
   print('478 NEED EARLY Ap',tag,flush=True);continue
  ai=F0.inv(a);V[4]=F0.mul(l,ai);V[5]=F0.mul(i,ai)
  Td=F0.mul(C(3),add(F0,C(2),V[4]))
  # H23,H19 and four lows: chosen rows exact q-degree <=2 and independent of t.
  def detq(x):
   V[2]=x
   return rankdet(F0,original(F0,V,range(6)))[1]
  Q0=jit(F0,detq)
  if Td:
   qg=[]; q_pivot=False
   for row,m in zip(raw,[2,4,4,4,4,6]):
    mx=max(k for a0,b0,k,c0 in row)
    L=[[] for _ in range(mx+1)]
    for a0,b0,k,c0 in row:L[k].append(([a0,b0],int(c0)%23))
    U=trim([via(F0,Z,V[:2]) for Z in L])
    q_pivot|=len(U)-1==m
    qg=GCD(qg,U,F0)
   if not q_pivot:
    print('478 NEED q LEADING',tag,True,len(Q0)-1,flush=True);continue
  else:
   if len(Q0)!=3:
    print('478 NEED q LEADING',tag,False,len(Q0)-1,flush=True);continue
   qg=Q0
  all_closed=True
  for e,g in DD(qg,F0):
   if not e%2:continue
   assert e==1
   Z=split_b(F0,d,len(g)-1,g)
   for q in Z:
    V[2]=q;V[3]=b''
    E=via(F0,data['E18'],V)
    if Td:
     V[3]=F0.mul(F0.mul(E,C(-1)),F0.inv(Td))
     rank,_=rankdet(F0,original(F0,V))
     if rank==6:
      print('478 original extra minor gives rank6',tag,flush=True)
     else:
      all_closed=False
      print('478 residual genuine matrix-compatible',tag,'rank',rank,flush=True)
    else:
     gg=[];Tintegral=False
     # At t=0,1,2,3 evaluate the whole original matrix once; each selected minor
     # has known degree bound from its number of t-linear high rows.
     MM=[]
     for n in range(4):
      V[3]=C(n);MM.append(original(F0,V))
     for idx in itertools.combinations(range(8),6):
      poly=jit(F0,lambda x:rankdet(F0,[MM[x[0] if x else 0][j] for j in idx])[1])
      if poly:
       Tintegral|=len(poly)-1==sum(j>=6 for j in idx)
       gg=GCD(gg,poly,F0)
       if Tintegral and (E or len(gg)==1):break
     if not(Tintegral and (E or len(gg)==1)):
      all_closed=False
      print('478 NEED Td',tag,'t_integral',Tintegral,'E',bool(E),'gcd',len(gg)-1,flush=True)
     else:print('478 original t-pivot closes',tag,flush=True)
  if all_closed:
   nclosed+=1
   closed.append(tag)
   print('478 CLOSED',tag,flush=True)
print('478 FULL CLOSED COUNT',nclosed,flush=True)

assert nclosed==7
assert [(d, f, b) for d,f,b in closed]==[
 (1,[1,9],[7]),(1,[1,11],[20]),(1,[1,13],[5]),(1,[1,18],[16]),
 (3,[1,2,10,7],None),(9,[1,2,12,0,6,22,0,0,4,3],None),(83,[1,19,1,14,3],None)]
print('479 MF25_CRITICAL_A1_7_OF_17_ODD_PACKETS_CLOSED')
