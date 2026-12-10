"""Certify actual high/low row identities through the cubic F2 jet."""
import pickle, sys
from pathlib import Path
from sympy import Poly, expand, together, sympify, symbols
from sympy.polys.rings import ring
from sympy.polys.domains import GF,QQ
domain=QQ
repo_root_631=Path(__file__).resolve().parent
src=repo_root_631/'mf625-Q22-char0-F2-tangency.py'
ss=src.read_text()
s=ss[:ss.index('P,S,R=Pp,S0,Rr')]
s=s.replace('p=Path(__file__).resolve().parent','p=repo_root_631')
s=s.replace('return expand(P.subs(U,0)+P.diff(U).subs(U,0)*U)','return expand(P.subs(U,0)+P.diff(U).subs(U,0)*U+P.diff(U,2).subs(U,0)*U**2/2+P.diff(U,3).subs(U,0)*U**3/6)')
exec(compile(s,str(src),'exec'))
orig=[qn]+Anew+Bnew
base=[Q]+H+O
assert all(expand(f.subs(U,0)-g)==0 for f,g in zip(orig,base))
P,S,R=Pp,S0,Rr
field,*gr=ring((L,P,S),domain,order='lex')
lf,pf,sf=gr
def cast(c):return domain(int(c.p))*domain(int(c.q))**(-1)
def conv(f):
 return field.from_dict({e:cast(c) for e,c in Poly(f,L,P,S).terms() if c})
def jets(f):
 f=Poly(f,U)
 return [conv(f.nth(j)) for j in range(4)]
zero=field.zero; one=field.one
def plus(a,b):return [x+y for x,y in zip(a,b)]
def minus(a,b):return [x-y for x,y in zip(a,b)]
def tmul(a,b):
 return [sum((a[j]*b[i-j] for j in range(i+1)),zero) for i in range(4)]
def tp(a,k):
 x=[one,zero,zero,zero]
 for _ in range(k):x=tmul(x,a)
 return x
a=jets(-orig[0].subs(K,0));b=jets(orig[0].coeff(K))
assert not Poly(orig[0],K).degree()>1
# Clear K using the actual same affine pivot through the second jet. Degrees
# in K can differ between constant/linear W terms, so clear the pair together.
pairs=[]
for i in range(1,7):
 f=orig[i]; y=W if i<4 else R
 assert Poly(f,y).degree()==1
 fs=[Poly(f.subs(y,0),K),Poly(f.coeff(y),K)]
 m=max(f0.degree() for f0 in fs)
 vv=[]
 for f0 in fs:
  z0=[zero,zero,zero,zero]
  for (k,),g in f0.terms():
   if not g:continue
   z0=plus(z0,tmul(jets(g),tmul(tp(a,k),tp(b,m-k))))
  vv.append(z0)
 pairs.append(vv)
h=[]
for i,jj in ((0,1),(0,2),(3,4),(3,5)):
 A,B=pairs[i];C,D=pairs[jj]
 h.append(minus(tmul(B,C),tmul(D,A)))
def inv_b_series(jet,n):
 # Divide out any common b(U)^n, only if exact in all three coefficients.
 h=tp(b,n)
 qq=[]
 for k in range(4):
  n0=jet[k]-sum((h[j]*qq[k-j] for j in range(1,k+1)),zero)
  q,r=n0.div([h[0]])
  if r:return None
  qq.append(q[0])
 return qq
for i,j in enumerate(h):
 for n in (3,2,1):
  hit=inv_b_series(j,n)
  if hit is not None:h[i]=hit;break
 print('raw reduced F2 series',i,[(len(f),max(map(sum,f.monoms())) if f else -1) for f in h[i]],flush=True)
for j in range(4):
 assert h[2][j]==-2*h[0][j]
 assert h[3][j]==2*h[0][j]-2*h[1][j]
 print("exact low/high row identities verified at F2 jet",j,flush=True)
print('MF25_Q22_CHAR0_THIRD_F2_634_OK',flush=True)
