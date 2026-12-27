#!/usr/bin/env python3
"""Exact original octic rank degree-fall trace generator.
Each derived row is a certified explicit scalar combination of independent
previous input rows; every coefficient checked in FLINT before output.
The emitted JSONL is a *candidate* for independent Lean verification.
No point enumeration, no changes to the original 177/185 input.
"""
import argparse,lzma,json,re,time,resource,hashlib,sys
from pathlib import Path
from array import array
from flint import nmod_mat
parser=argparse.ArgumentParser();parser.add_argument('archive');parser.add_argument('chart',type=int,choices=[177,185])
parser.add_argument('--degree',type=int,default=5);parser.add_argument('--stop-round',type=int,default=16)
parser.add_argument('--summary-only',action='store_true')
args=parser.parse_args()
resource.setrlimit(resource.RLIMIT_AS,(2048*1024**2,2048*1024**2))
path=Path(args.archive);assert hashlib.sha256(path.read_bytes()).hexdigest()=="cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425"
A=json.loads(lzma.open(path,'rb').read())
base=list('gxtucr');dirs=list('afsnm');vs=list('afgxtucsrnm');p=10007
def parse(text):
 out={}
 for term in re.findall(r'[+-]?[^+-]+',text.strip().replace(' ','')):
  c=-1 if term.startswith('-') else 1;e=[0]*11
  for z in term.lstrip('+-').split('*'):
   if z.isdigit():c*=int(z);continue
   v,_,b=z.partition('^');e[vs.index(v)]+=int(b) if b else 1
  key=(tuple(e[vs.index(v)] for v in base),tuple(e[vs.index(v)] for v in dirs))
  out[key]=(out.get(key,0)+c)%p
 return out
def mon(deg,n=6):
 if deg<0:return
 if n==1:
  for k in range(deg+1):yield (k,)
 else:
  for k in range(deg+1):
   for t in mon(deg-k,n-1):yield (k,)+t
D=args.degree
cols=sorted([(e,k) for e in mon(D) for k in range(5)],key=lambda x:(-sum(x[0]),x[0],x[1]));ix={x:k for k,x in enumerate(cols)}
N=len(cols);const=next(j for j,(e,k) in enumerate(cols) if sum(e)==0)
R=[parse(x) for x in A[args.chart][2].split('\n',2)[2].split(',')];assert len(R)==26
B=R[:3];V=R[3:11];rows=[];desc=[]
for j,q in enumerate(B):
 assert all(sum(v)==0 for e,v in q)
 for k in range(5):
  rows.append({(e,k):c for (e,v),c in q.items()});desc.append(('base',j,k))
for j,q in enumerate(V):
 assert all(sum(v)==1 for e,v in q)
 rows.append({(e,v.index(1)):c for (e,v),c in q.items()});desc.append(('dir',j))
data=[]
def emit(o):
 if not args.summary_only:print(json.dumps(o,separators=(',',':')),flush=True)
def pairs(v):return [(j,int(c)) for j,c in enumerate(v) if c]
def newrow(v,why):
 ident=len(data);v=array('H',v);assert len(v)==N and all(0<=c<p for c in v);data.append(v)
 emit(dict(id=ident,pairs=pairs(v),**why));return ident
def vec(q):
 v=array('H',[0])*N
 for (e,k),c in q.items():v[ix[(e,k)]]=c
 return v
def shift(src,e):
 v=array('H',[0])*N
 for j,c in pairs(data[src]):
  m,k=cols[j];target=(tuple(a+b for a,b in zip(m,e)),k);v[ix[target]]=c
 return v
def mat(ids,js=None):
 if js is None:
  M=nmod_mat(len(ids),N,p)
  for i,ident in enumerate(ids):
   for j,c in pairs(data[ident]):M[i,j]=c
 else:
  M=nmod_mat(len(ids),len(js),p)
  for i,ident in enumerate(ids):
   v=data[ident]
   for j,k in enumerate(js):
    if v[k]:M[i,j]=int(v[k])
 return M
def pivots(Q,r):
 start=0;ls=[]
 for i in range(r):
  j=next(j for j in range(start,Q.ncols()) if Q[i,j]);ls.append(j);start=j+1
 return ls
emit(dict(kind='header',chart=args.chart,degree=D,characteristic=p,base=base,directions=dirs,keys=cols))
ids=[]
for j,q in enumerate(rows):
 orig=newrow(vec(q),dict(kind='original',descriptor=desc[j]))
 deg=max(sum(e) for e,k in q)
 for m in mon(D-deg):
  ids.append(orig if not sum(m) else newrow(shift(orig,m),dict(kind='shift',source=orig,exponents=m)))
oldpiv=set();actualRanks=[];expected={185:[803,1171,1327,1412,1531,1627,1818,2199,2301],177:[697,974,1123,1150,1158,1158]}
for it in range(args.stop_round+1):
 ti=time.time();M=mat(ids);T,rr=M.transpose().rref(inplace=True);I=pivots(T,rr);del T,M
 indep=[ids[j] for j in I];Q,r=mat(indep).rref(inplace=True);assert r==rr
 J=pivots(Q,r);piv=set(J);assert oldpiv<=piv
 actualRanks.append(r)
 if D==5 and it<len(expected[args.chart]):assert r==expected[args.chart][it],(it,r,expected[args.chart][it])
 newLow=[z for z,j in enumerate(J) if sum(cols[j][0])<D and j not in oldpiv]
 # A previously proven constant must be retained even if another pass is needed.
 target=[z for z,j in enumerate(J) if j>=const]
 if len(target)==5:
  assert all(z in newLow for z in target) or all(j in piv for j in range(const,N))
 print('rank',it,r,'new low',len(newLow),'units',len(target),'secs',round(time.time()-ti,3),file=sys.stderr,flush=True)
 emit(dict(kind='round',round=it,rank=r,newLow=len(newLow),pivotcols=J))
 if not newLow:break
 # Exact coefficient matrix U for the selected low rows: inverse of original
 # independent raw rows restricted to pivot columns. Each Q row has unit
 # coordinates on those columns, hence its inverse-row coefficients.
 Ap=mat(indep,J);inv=Ap.inv();del Ap
 W=nmod_mat(len(newLow),r,p)
 for k,z in enumerate(newLow):
  for j in range(r):
   c=inv[z,j]
   if c:W[k,j]=c
 del inv
 # Independent exact modular matrix multiplication checks all candidate identities.
 raw=mat(indep);chk=W*raw;del raw
 newids=[];unitids={};coeffCount=0
 for k,z in enumerate(newLow):
  v=array('H',[0])*N
  for j in range(N):
   c=int(Q[z,j]);assert int(chk[k,j])==c
   v[j]=c
  w=[(indep[j],int(W[k,j])) for j in range(r) if W[k,j]]
  coeffCount+=len(w)
  ident=newrow(v,dict(kind='linear',round=it,weights=w,pivot=J[z]))
  newids.append(ident)
  if J[z]>=const:
   assert pairs(v)==[(J[z],1)]
   unitids[cols[J[z]][1]]=ident
 del Q,chk,W
 print('verified round identities',it,len(newids),'coefficients',coeffCount,file=sys.stderr,flush=True)
 emit(dict(kind='roundDone',round=it,rank=r,coefficientCount=coeffCount))
 if len(target)==5:
  assert len(unitids)==5,unitids
  emit(dict(kind='complete',units=unitids,ranks=actualRanks))
  print('ALL FIVE ACTUAL CONSTANT DIRECTIONS: exact candidate',unitids,file=sys.stderr,flush=True)
  break
 if it==args.stop_round:break
 ids=indep[:]
 for src in newids:
  for j in range(6):
   e=tuple(1 if k==j else 0 for k in range(6))
   ids.append(newrow(shift(src,e),dict(kind='shift',source=src,exponents=e)))
 oldpiv=piv
else:raise RuntimeError('unexpected loop exit')
