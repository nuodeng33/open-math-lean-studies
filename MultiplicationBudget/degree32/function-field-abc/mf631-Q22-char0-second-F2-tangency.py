"""Compute exact first and second F2 normal numerators with algebraic high-row graph."""
import pickle, sys
from pathlib import Path
from sympy import Poly, expand, together, sympify, symbols
from sympy.polys.rings import ring
from sympy.polys.domains import GF,QQ
domain=QQ
p0=0
repo_root_631=Path(__file__).resolve().parent
src=repo_root_631/'mf625-Q22-char0-F2-tangency.py'
ss=src.read_text()
s=ss[:ss.index('P,S,R=Pp,S0,Rr')]
s=s.replace('p=Path(__file__).resolve().parent','p=repo_root_631')
s=s.replace('return expand(P.subs(U,0)+P.diff(U).subs(U,0)*U)','return expand(P.subs(U,0)+P.diff(U).subs(U,0)*U+P.diff(U,2).subs(U,0)*U**2/2)')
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
 return [conv(f.nth(j)) for j in range(3)]
zero=field.zero; one=field.one
def plus(a,b):return [x+y for x,y in zip(a,b)]
def minus(a,b):return [x-y for x,y in zip(a,b)]
def tmul(a,b):
 return [sum((a[j]*b[i-j] for j in range(i+1)),zero) for i in range(3)]
def tp(a,k):
 x=[one,zero,zero]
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
  z0=[zero,zero,zero]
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
 for k in range(3):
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
qe=Poly(sympify((repo_root_631/'mf607-simultaneous-Q22.txt').read_text()),P,S).clear_denoms()[1].primitive()[1].as_expr()
# Use the actual monic-leading high eliminant from 607, not a random factor.
m0=base[1].coeff(W)*base[2].subs(W,0)-base[2].coeff(W)*base[1].subs(W,0)
aa=-base[0].subs(K,0);bb=base[0].coeff(K)
m0=together(m0.subs(K,aa/bb)).as_numer_denom()[0]
basis=[conv(m0).monic(),conv(qe).monic()]
assert [z.LM for z in basis]==[(6,0,0),(0,22,0)]
def red(f):
 return f.rem(basis) if f and (f.degree(0)>=6 or f.degree(1)>=22) else f
def mul(*xs):
 v=one
 for x in xs:v=red(v*x)
 return v
# Differentiate before reducing: reductions along the plane relation are not
# interchangeable with off-curve partial derivatives.
fs=[[red(t[0].diff(x)) for x in (sf,lf)] for t in h]
D=red(mul(fs[0][0],fs[1][1])-mul(fs[0][1],fs[1][0]))
VS=red(-mul(h[0][1],fs[1][1])+mul(h[1][1],fs[0][1]))
VL=red(-mul(fs[0][0],h[1][1])+mul(fs[1][0],h[0][1]))
print('D VS VL',len(D),len(VS),len(VL),flush=True)
# First-order consistency can be checked immediately.
for j in (2,3):
 y=red(mul(D,h[j][1])+mul(VS,fs[j][0])+mul(VL,fs[j][1]))
 print('first normal',j,len(y),flush=True)
 assert not y
SS,SL,LL,DS,DL,DD=[mul(*xy) for xy in ((VS,VS),(VS,VL),(VL,VL),(D,VS),(D,VL),(D,D))]
second=[]
for i in range(4):
 u0,u1,u2=h[i]
 v=mul(u2,DD)+mul(u1.diff(sf),DS)+mul(u1.diff(lf),DL)+(
   mul(u0.diff(sf).diff(sf),SS)+mul(u0.diff(lf).diff(lf),LL))*cast(sympify('1/2'))+mul(u0.diff(sf).diff(lf),SL)
 second.append(red(v))
 print('second driver',i,len(second[-1]),flush=True)
US=red(-mul(second[0],fs[1][1])+mul(second[1],fs[0][1]))
UL=red(-mul(fs[0][0],second[1])+mul(fs[1][0],second[0]))
for j in (2,3):
 y=red(mul(D,second[j])+mul(US,fs[j][0])+mul(UL,fs[j][1]))
 print('second normal',j,len(y),flush=True)
 assert not y
print('MF25_Q22_CHAR0_SECOND_F2_TANGENCY_631_OK',flush=True)
