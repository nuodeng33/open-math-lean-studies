from ctypes import CDLL,Structure,c_int,c_void_p,c_size_t,POINTER,byref,create_string_buffer
from pathlib import Path
import json,sys
class Z(Structure):
 _fields_=[("alloc",c_int),("size",c_int),("dat",c_void_p)]
g=CDLL("libgmp.so.10")
ini=g.__gmpz_init;ini.argtypes=[POINTER(Z)]
clr=g.__gmpz_clear;clr.argtypes=[POINTER(Z)]
imp=g.__gmpz_import;imp.argtypes=[POINTER(Z),c_size_t,c_int,c_size_t,c_int,c_size_t,c_void_p]
exp=g.__gmpz_export;exp.argtypes=[c_void_p,POINTER(c_size_t),c_int,c_size_t,c_int,c_size_t,POINTER(Z)]
exp.restype=c_void_p
mul=g.__gmpz_mul;mul.argtypes=[POINTER(Z)]*3
def gmp_mul(a,b):
 A,B,C=Z(),Z(),Z()
 for x in (A,B,C):ini(byref(x))
 try:
  ab=abs(a).to_bytes(max(1,(a.bit_length()+7)//8),'little')
  bb=abs(b).to_bytes(max(1,(b.bit_length()+7)//8),'little')
  imp(byref(A),len(ab),-1,1,0,0,ab);imp(byref(B),len(bb),-1,1,0,0,bb)
  mul(byref(C),byref(A),byref(B))
  arr=create_string_buffer(len(ab)+len(bb));n=c_size_t()
  exp(arr,byref(n),-1,1,0,0,byref(C))
  ans=int.from_bytes(arr.raw[:n.value],'little')
  return ans if (a<0)==(b<0) else -ans
 finally:
  for x in (A,B,C):clr(byref(x))
def add(P,Q,sg=1):
 R=P.copy()
 for z,c in Q.items():
  v=R.get(z,0)+sg*c
  if v:R[z]=v
  else:R.pop(z,None)
 return R
def times(P,Q):
 if not P or not Q:return {}
 if len(P)*len(Q)<2000:
  R={}
  for (i,j),c in P.items():
   for (k,l),e in Q.items():R[i+k,j+l]=R.get((i+k,j+l),0)+c*e
  return {v:c for v,c in R.items() if c}
 mx1=max(i for i,j in P);mx2=max(i for i,j in Q)
 my1=max(j for i,j in P);my2=max(j for i,j in Q)
 stride=my1+my2+1
 W=(max(abs(c).bit_length() for c in P.values())+max(abs(c).bit_length() for c in Q.values())
     +min(len(P),len(Q)).bit_length()+3+7)//8
 def pack(S,mx,my):
  buf1=bytearray((mx*stride+my+1)*W);buf2=bytearray(len(buf1))
  for (i,j),c in S.items():
   at=(i*stride+j)*W
   dst=buf1 if c>0 else buf2
   dst[at:at+W]=abs(c).to_bytes(W,'little')
  return int.from_bytes(buf1,'little')-int.from_bytes(buf2,'little')
 A,B=pack(P,mx1,my1),pack(Q,mx2,my2)
 C=gmp_mul(A,B)
 N=(mx1+mx2+1)*stride
 buf=abs(C).to_bytes(N*W,'little')
 mask=1<<(8*W);half=mask//2;sgn=-1 if C<0 else 1
 out={};carry=0
 for k in range(N):
  c=int.from_bytes(buf[k*W:(k+1)*W],'little')+carry
  if c>=half:c-=mask;carry=1
  else:carry=0
  if c:out[divmod(k,stride)]=sgn*c
 assert not carry
 return out
def split(G):
 out=[{} for _ in range(max(k for i,j,k,c in G)+1)]
 for i,j,k,c in G:
  if int(c):out[k][i,j]=int(c)
 return out
def sylv(f,g):
 m,n=len(f)-1,len(g)-1
 return [[{}]*j+f[::-1]+[{}]*(n-j-1) for j in range(n)] + [[{}]*j+g[::-1]+[{}]*(m-j-1) for j in range(m)]
def det(M):
 N=len(M);dp={0:{(0,0):1}}
 for rr in M:
  D={}
  for mask,B in dp.items():
   for j,T in enumerate(rr):
    if mask>>j&1 or not T:continue
    d=mask|1<<j;v=times(B,T)
    s=(-1 if (mask>>(j+1)).bit_count()%2 else 1)
    D[d]=add(D.get(d,{}),v,s)
  dp={m:v for m,v in D.items() if v}
 return dp[(1<<N)-1]
P=Path(sys.argv[1]);roots=[split(z) for z in json.loads(P.read_text())]
assert [len(p)-1 for p in roots]==[2,4,4,4,4,6]
S=[]
for i,g1 in enumerate(roots[1:],1):
 R=det(sylv(roots[0],g1))
 print('458 projected exact support',i,len(R),max(x+y for x,y in R),max(x for x,y in R),max(y for x,y in R),flush=True)
 S.append([[i,j,str(c)] for (i,j),c in sorted(R.items())])
 Path(sys.argv[2]).write_text(json.dumps(S,separators=(',',':')))
