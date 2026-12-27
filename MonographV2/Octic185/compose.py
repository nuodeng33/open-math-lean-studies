#!/usr/bin/env python3
"""Compose actual Q185 degree-fall trace backwards into 23 original row
cofactor polynomials, one requested direction at a time. Exact coefficient
identities are verified directly in FLINT. No new rank solve or point testing.
"""
import argparse,json,lzma,re,sys,hashlib,resource,functools,time
from pathlib import Path
from flint import nmod_mpoly_ctx
ap=argparse.ArgumentParser();ap.add_argument('archive');ap.add_argument('trace');ap.add_argument('direction',type=int,choices=range(5));ap.add_argument('--summary-only',action='store_true');args=ap.parse_args()
resource.setrlimit(resource.RLIMIT_AS,(2048*1024**2,2048*1024**2))
path=Path(args.archive);assert hashlib.sha256(path.read_bytes()).hexdigest()=="cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425"
A=json.loads(lzma.open(path,'rb').read());p=10007;vs=list('gxtucr');dirs=list('afsnm');C=nmod_mpoly_ctx.get(vs,p,'degrevlex');Z=C.constant(0);O=C.constant(1)
root=Path(args.trace);man=json.loads((root/'manifest.json').read_text());assert man['complete'];fds=[]
for r in man['files']:
 q=root/r['file'];assert q.stat().st_size==r['bytes']
 with q.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==r['sha256']
 fds.append(q.open('rb'))
meta={};complete=None
for fidx,fd in enumerate(fds):
 pos=fd.tell()
 for line in iter(fd.readline,b''):
  r=json.loads(line)
  if r.get('kind')=='header':assert r['chart']==185
  if r.get('kind')=='complete':complete=r
  if 'id' in r:
   id=r['id'];meta[id]=(fidx,pos)
  pos=fd.tell()
assert complete and len(complete['units'])==5
@functools.lru_cache(maxsize=16)
def get(i):
 j,pos=meta[i];fd=fds[j];fd.seek(pos);r=json.loads(fd.readline());assert r['id']==i;return r
target=complete['units'][str(args.direction)];weights={target:O};result=[Z]*23;steps=0
for i in sorted(meta,reverse=True):
 if i not in weights:continue
 q=weights.pop(i)
 if not q:continue
 r=get(i);kind=r['kind'];steps+=1
 if kind=='original':
  d=r['descriptor'];tag=5*d[1]+d[2] if d[0]=='base' else 15+d[1]
  result[tag]+=q
 elif kind=='shift':
  j=r['source'];z=q*C.from_dict({tuple(r['exponents']):1});weights[j]=weights.get(j,Z)+z
 else:
  assert kind=='linear'
  for j,c in r['weights']:weights[j]=weights.get(j,Z)+c*q
 if steps%100==0:print('reverse',i,steps,'live',len(weights),'terms',sum(map(len,weights.values())),file=sys.stderr,flush=True)
assert not any(weights.values())
def parse(text):
 out={}
 for term in re.findall(r'[+-]?[^+-]+',text.strip().replace(' ','')):
  c=-1 if term.startswith('-') else 1;e=[0]*6;d=None
  for z in term.lstrip('+-').split('*'):
   if z.isdigit():c*=int(z);continue
   v,_,b=z.partition('^');k=int(b) if b else 1
   if v in vs:e[vs.index(v)]+=k
   else:assert v in dirs and d is None and k==1;d=v
  key=(tuple(e),d);out[key]=(out.get(key,0)+c)%p
 return out
R=[parse(q) for q in A[185][2].split('\n',2)[2].split(',')[:11]]
def col(q,d):return C.from_dict({e:c for (e,k),c in q.items() if k==d})
base=[col(q,None)for q in R[:3]]
rows=[]
for b in base:
 for k in range(5):rows.append([b if l==k else Z for l in range(5)])
for q in R[3:]:rows.append([col(q,d)for d in dirs])
assert len(rows)==23
for k in range(5):
 lhs=sum((z*r[k] for z,r in zip(result,rows)),Z)
 assert lhs==(O if k==args.direction else Z),('direct verify',args.direction,k)

# Normalize only the 8 direction cofactors modulo the exact common
# (already independently certified) ten base generators. Then derive
# each scalar residual directly by exact division into those generators.
GB=[col(parse(q),None)for q in A[185][3].split('[',1)[1].split(']')[0].split(',')[5:]]
assert len(GB)==10 and GB==[col(parse(q),None)for q in A[177][3].split('[',1)[1].split(']')[0].split(',')[5:]]
def norm(q):
 orig=q;co=[Z]*10;changed=True;rounds=0
 while changed:
  changed=False;rounds+=1
  for i,g in enumerate(GB):
   w,r=divmod(q,g)
   if w:
    co[i]+=w;q=r;changed=True
  assert rounds<500
 assert orig==q+sum((a*b for a,b in zip(co,GB)),Z)
 return q,co
direct=[]
for j,w in enumerate(result[15:]):
 v,_=norm(w);direct.append(v);print('normalized direction cofactor',j,len(w),'→',len(v),file=sys.stderr,flush=True)
bc=[]
for k in range(5):
 f=(O if k==args.direction else Z)-sum((z*rows[15+j][k]for j,z in enumerate(direct)),Z)
 rem,c=norm(f);assert not rem,('nonzero residual',k)
 bc.append(c);print('base correction',k,'terms',sum(map(len,c)),file=sys.stderr,flush=True)
for k in range(5):
 lhs=sum((z*rows[15+j][k]for j,z in enumerate(direct)),Z)+sum((z*b for z,b in zip(bc[k],GB)),Z)
 assert lhs==(O if k==args.direction else Z)
# P rank-one residual from same compact Q cofactor vectors: no trace replay.
RP=[parse(q)for q in A[177][2].split('\n',2)[2].split(',')[:11]]
assert RP[:3]==R[:3] and all(col(q,d)==col(r,d)for q,r in zip(RP[3:],R[3:])for d in dirs[:-1])
delta=sum((z*(col(q,'m')-col(r,'m'))for z,q,r in zip(direct,RP[3:],R[3:])),Z)
delta,dc=norm(delta)
def ser(q):return [[list(map(int,e)),int(c)] for e,c in sorted(q.to_dict().items()) if c]
allq=direct+[q for row in bc for q in row]
out=dict(schema='octic-q185-compact-cofactor-v1',chart=185,target=args.direction,unitId=target,
 directionCofactor=[ser(q)for q in direct],baseCofactor=[[ser(q)for q in row]for row in bc],
 pResidual=ser(delta),pResidualBaseCorrection=[ser(q)for q in dc],
 terms=[len(q)for q in allq],degree=[int(q.total_degree()) if q else 0 for q in allq],
 maxima=[list(map(int,q.degrees())) if q else [0]*6 for q in allq])
s=json.dumps(out,separators=(',',':'))
print('actual compact cofactor',args.direction,'terms',sum(out['terms']),'max degree',max(out['degree']),'maxima',[max(v[i]for v in out['maxima'])for i in range(6)],'P delta terms',len(delta),'bytes',len(s),'sha',hashlib.sha256(s.encode()).hexdigest(),file=sys.stderr,flush=True)
if not args.summary_only:print(s)
