"""Exact natural leading equations with only the first late freeze Y6."""
from pathlib import Path
from sympy import *
from itertools import combinations
from pickle import dump
p=Path(__file__).resolve().parent
src=p/'mf579-simultaneous-quad-branch-membership.py'
s=src.read_text();__file__=str(src)
s=s[:s.index('# t-linear degree2')]
s=s.replace("U,Z,T=symbols('F2 F3 F5')","U,Z,T,F6=symbols('F2 F3 F5 F6')")
s=s.replace('q, W)','q, W,F6)').replace('q,W,X,S0)','q,W,X,S0,F6)')
s=s.replace('3:Hh*Z,5:A*Hh*T','3:Hh*Z,5:A*Hh*T,6:A*F6')
s=s.replace("BB,F2,F3,F5'","BB,F2,F3,F5,F6'")
s=s.replace('br,f2,f3,f5=Zz','br,f2,f3,f5,late4=Zz')
s=s.replace('+y5*Xr**27).rem(DR)','+y5*Xr**27+ar*late4*Xr**26).rem(DR)')
s=s.replace('bb,uf,zf,tf),val','bb,uf,zf,tf,latepow),val')
s=s.replace('ix+iy+sum(dr)>3','ix+iy+sum(dr)+latepow>3')
s=s.replace('Bb**bb*U**uf*Z**zf*T**tf','Bb**bb*U**uf*Z**zf*T**tf*F6**latepow')
# With the new variable included, a nonzero linear late freeze in H23/low11 is permitted.
exec(compile(s,str(src),'exec'))
freeze={U:0,Z:0,T:0,Bb:1}
drop={I:0,J:0,q:0,Rr:0,W:0}
def angf(P,k):return expand(homogeneous(P,k).subs(freeze).subs(drop))
hel=angf(Gs[23],1)
assert hel.coeff(V)==2
vv=-hel.subs(V,0)/2
assert expand((homogeneous(Ls[11],1)-Bb*homogeneous(Gs[23],1)).subs(freeze)-80*q)==0
def jet(P):
 P=P.subs(V,vv).subs(X,1)
 return expand(P.subs(F6,0)+P.diff(F6).subs(F6,0)*F6)
jA=-angf(Ls[9],2).subs(V,vv)/2
iA=angf(Ls[7],2).subs(V,vv)/4-jA
Anew=[]
for n in (17,18,15):
 f=angf(Gs[n],3)+W*homogeneous(Gs[n],2).coeff(W,1).subs(freeze).subs(drop)
 Anew.append(jet(f))
Bnew=[]
for n in (5,6,3):
 zz=expand(homogeneous(Ls[n],2).subs(freeze).subs({I:I+3*Rr,J:J+3*Rr},simultaneous=True))
 tc=sum(c*prod(w**j for w,j in zip((Rr,I,J),ex)) for ex,c in Poly(zz,Rr,I,J).terms() if sum(ex)==1)
 Bnew.append(jet(angf(Ls[n],3)+tc.subs({I:iA,J:jA},simultaneous=True)))
Fs=[jet(angf(Gs[19],2))]+Anew+Bnew
# Independently regenerate the zero-F6 first system by the verified 622 prefix.
control=p/'mf622-simultaneous-rescaled-weight-gap.py'
rs={'__file__':str(control)}
prime_prefix=control.read_text().split('E=symbols')[0]
exec(compile(prime_prefix,str(control),'exec'),rs)
xs=(Pp,S0,L,K,W,Rr)
base=[rs['Q']]+rs['H']+rs['O']
assert all(expand(a.subs(F6,0)-b)==0 for a,b in zip(Fs,base))
G=[expand(a.diff(F6)) for a in Fs]
F=base
P,S,R=Pp,S0,Rr
from sympy.polys.domains import GF
import sys
prime=int(sys.argv[1]) if len(sys.argv)>1 else 7
domain=GF(prime) if prime else QQ
from sympy.polys.domains import QQ
from sympy.polys.rings import ring
V,*vs=ring((L,P,S),domain,order='lex')
T=V.to_field()
def cmod(c):return domain(int(c.p))/domain(int(c.q))
def from_small(f):return V.from_dict({(e[2],e[0],e[1]):cmod(c) for e,c in Poly(f,*xs[:3]).terms()})
q=Poly(sympify((p/'mf607-simultaneous-Q22.txt').read_text()),P,S).clear_denoms()[1].primitive()[1].as_expr()
hd=F[0].coeff(K); hn=-F[0].subs(K,0)
m0=F[1].coeff(W)*F[2].subs(W,0)-F[2].coeff(W)*F[1].subs(W,0)
m0=together(m0.subs(K,hn/hd)).as_numer_denom()[0]
basis=[from_small(m0).monic(),from_small(q).monic()]
print('leading monomials', [f.LM for f in basis],flush=True)
assert [f.LM for f in basis]==[(6,0,0),(0,22,0)]
def red(f):
 if f and (f.degree(0)>=6 or f.degree(1)>=22):return f.rem(basis)
 return f
def mul(*a):
 q=V.one
 for t in a:q=red(q*t)
 return q
def powp(a,n):
 q=V.one
 for _ in range(n):q=mul(q,a)
 return q
def subst(F,n0=None):
 ff=Poly(F,*xs)
 ml=tuple(ff.degree(x) if not ff.is_zero else 0 for x in xs[3:]) if n0 is None else n0
 v=[]
 for (n,d),m in zip(vals,ml):
  v.append([mul(powp(n,j),powp(d,m-j)) for j in range(m+1)])
 su=V.zero
 for e,c in ff.terms():
  if c:su+=mul(V.one.mul_monom((e[2],e[0],e[1]))*cmod(c), *(w[j] for w,j in zip(v,e[3:])))
 return red(su),mul(*(powp(d,k) for (n,d),k in zip(vals,ml)))
def rat(f):
 n,d=subst(f)
 return T.new(n,d)
vals=[(V.zero,V.one)]*3
k=rat(hn)/rat(hd); vals[0]=k.numer,k.denom
w=-rat(F[1].subs(W,0))/rat(F[1].coeff(W)); vals[1]=w.numer,w.denom
r=-rat(F[4].subs(R,0))/rat(F[4].coeff(R)); vals[2]=r.numer,r.denom
print('substitution sizes',[(len(n),len(d)) for n,d in vals],flush=True)
raw=[[f.diff(x) for x in (K,W,R,S,L)]+[g] for f,g in zip(F,G)]
M=[]
for row in raw:
 ml=tuple(max([0]+[Poly(v,*xs).degree(x) for v in row if v]) for x in xs[3:])
 M.append([subst(f,ml)[0] for f in row])
print('cleared jacobian row supports',[[len(x) for x in line] for line in M],flush=True)
a,c,e=M[0][0],M[1][1],M[4][2]
assert all([a,c,e])
A=[]
for j in (2,3,5,6):
 T=[]
 for col in (3,4,5):
  sj=mul(a,c,e,M[j][col])-mul(c,e,M[j][0],M[0][col])
  sj-=mul(e,M[j][1],mul(a,M[1][col])-mul(M[1][0],M[0][col]))
  sj-=mul(c,M[j][2],mul(a,M[4][col])-mul(M[4][0],M[0][col]))
  T.append(red(sj))
 A.append(T)
 print('three-column reduced normal row',j,[len(x) for x in T],flush=True)
det=red(mul(A[0][0],A[1][1])-mul(A[0][1],A[1][0]))
g=[]
for j in (2,3):
 col=mul(det,A[j][2])-mul(A[j][0],mul(A[0][2],A[1][1])-mul(A[1][2],A[0][1]))+mul(A[j][1],mul(A[0][2],A[1][0])-mul(A[1][2],A[0][0]))
 g.append(red(col))
 print('normal generator',j,len(g[-1]),[g[-1].degree(k) for k in range(3)],flush=True)

assert g==[V.zero,V.zero]
print("MF25_Q22_CHAR0_F6_TANGENCY_634_OK",flush=True)
