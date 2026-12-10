"""Compute exact first and second F2 normal numerators with algebraic high-row graph."""
import pickle, sys
from pathlib import Path
from sympy import Poly, expand, together, sympify, symbols
from sympy.polys.rings import ring
from sympy.polys.domains import GF,QQ
p0=int(sys.argv[1]) if len(sys.argv)>1 else 7
domain=GF(p0) if p0 else QQ
repo_root_631=Path(__file__).resolve().parent
src=repo_root_631/'mf627-Q22-char0-F4-tangency.py'
ss=src.read_text().split('freeze={')[0].replace('p=Path(__file__).resolve().parent','p=repo_root_631')
exec(compile(ss,str(src),'exec'))
f0={Z:0,T:0,Bb:1}
drop={I:0,J:0,q:0,Rr:0,W:0}
def angf(P,k):
 return expand(homogeneous(P,k).subs(f0).subs(drop))
hel=angf(Gs[23],1)
assert hel.coeff(V)==2
vv=-hel.subs(V,0)/2
def trunc(a):
 z=Poly(a,U,F4)
 return expand(sum(z.nth(i,j)*U**i*F4**j for i in range(2) for j in range(2)))
def prep(P):
 return trunc(P.subs(V,vv).subs(X,1))
jA=-angf(Ls[9],2).subs(V,vv)/2
iA=trunc((angf(Ls[7],2).subs(V,vv)+2*(U-2)*jA)/4)
Anew=[]
for n in (17,18,15):
 f=angf(Gs[n],3)+W*homogeneous(Gs[n],2).coeff(W,1).subs(f0).subs(drop)
 Anew.append(prep(f))
Bnew=[]
for n in (5,6,3):
 t=expand(homogeneous(Ls[n],2).subs(f0).subs({I:I+(3-U)*Rr,J:J+3*Rr},simultaneous=True))
 tc=sum(c*prod(w**j for w,j in zip((Rr,I,J),ex)) for ex,c in Poly(t,Rr,I,J).terms() if sum(ex)==1)
 Bnew.append(prep(angf(Ls[n],3)+tc.subs({I:iA,J:jA},simultaneous=True)))
orig=[prep(angf(Gs[19],2))]+Anew+Bnew
control=repo_root_631/'mf622-simultaneous-rescaled-weight-gap.py'
rs={'__file__':str(control)}
exec(compile(control.read_text().split('E=symbols')[0],str(control),'exec'),rs)
base=[rs['Q']]+rs['H']+rs['O']
assert all(expand(f.subs({U:0,F4:0})-g)==0 for f,g in zip(orig,base))
P,S,R=Pp,S0,Rr
field,*gr=ring((L,P,S),domain,order='lex')
lf,pf,sf=gr
def cast(c):return domain(int(c.p))*domain(int(c.q))**(-1)
def conv(f):
 return field.from_dict({e:cast(c) for e,c in Poly(f,L,P,S).terms() if c})
def jets(f):
 f=Poly(f,U,F4)
 return [conv(f.nth(j%2,j//2)) for j in range(4)]
zero=field.zero; one=field.one
def plus(a,b):return [x+y for x,y in zip(a,b)]
def minus(a,b):return [x-y for x,y in zip(a,b)]
def tmul(a,b):
 return [sum((a[j]*b[i^j] for j in range(4) if j&i==j),zero) for i in range(4)]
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
  n0=jet[k]-sum((h[j]*qq[k^j] for j in range(1,4) if j&k==j),zero)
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
def first(k):
 VS=red(-mul(h[0][k],fs[1][1])+mul(h[1][k],fs[0][1]))
 VL=red(-mul(fs[0][0],h[1][k])+mul(fs[1][0],h[0][k]))
 for j in (2,3):
  y=red(mul(D,h[j][k])+mul(VS,fs[j][0])+mul(VL,fs[j][1]))
  assert not y
 return VS,VL
s,l=first(1)
t,m=first(2)
DD=mul(D,D)
second=[]
for i in range(4):
 u0,u,v,mix=h[i]
 value=mul(mix,DD)+mul(u.diff(sf),D,t)+mul(u.diff(lf),D,m)+mul(v.diff(sf),D,s)+mul(v.diff(lf),D,l)
 value+=mul(u0.diff(sf).diff(sf),s,t)+mul(u0.diff(lf).diff(lf),l,m)+mul(u0.diff(sf).diff(lf),s,m)+mul(u0.diff(sf).diff(lf),l,t)
 second.append(red(value))
 print('mixed driver',i,len(second[-1]),flush=True)
US=red(-mul(second[0],fs[1][1])+mul(second[1],fs[0][1]))
UL=red(-mul(fs[0][0],second[1])+mul(fs[1][0],second[0]))
sizes=[]
for j in (2,3):
 y=red(mul(D,second[j])+mul(US,fs[j][0])+mul(UL,fs[j][1]))
 print('mixed normal',j,len(y),flush=True)
 sizes.append(len(y))
print('MF25_Q22_F2F4_MIXED_NORMAL',p0,sizes,flush=True)

assert sizes==[0,0]
print('MF25_Q22_CHAR0_F2F4_MIXED_634_OK',flush=True)
