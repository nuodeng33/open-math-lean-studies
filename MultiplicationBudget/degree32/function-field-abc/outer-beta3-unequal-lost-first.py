LABEL='first'
from pickle import load
from functools import reduce
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,G,O=load(open('/tmp/mf25-beta3-first-unbounded-normal-scout.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns); GG=K.from_dict(G)
def c(F,n,i):
 j=ns.index(n)
 return K.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in F.to_dict().items()if e[j]==i})
def sat(F,G):
 while F and (d:=F.gcd(G)).total_degree()>0:F=F//d
 return F
def sub(F,n,L,M):
 if not F:return F
 d=F.degrees()[ns.index(n)]
 return sum((c(F,n,i)*M**i*L**(d-i)for i in range(d+1)),K.constant(0))
def fc(F):return [(f.degrees()[:2],m) for f,m in F.factor()[1]] if F else None
def rcover(Fs):
 a=Fs[0]; es=[a.resultant(b,'b') for b in Fs[1:]]
 return fc(reduce(lambda a,b:a.gcd(b),es))
from sympy import Symbol,Poly,Rational
from sympy.polys.domains import QQ
from sympy.polys.agca.extensions import FiniteExtension
from sympy.polys.rings import ring
x=Symbol('x')
def test(R,Fs,G):
 assert R
 expect = (([(1,1),(2,1),(3,1)] if mode=='qfast' else [(1,1),(3,1),(3,1)]) if LABEL=='first' else ([(1,4),(2,4)] if mode=='qfast' else [(3,4)]))
 assert sorted((int(f.degrees()[1]),m) for f,m in R.factor()[1])==expect
 for p,m in R.factor()[1]:
  d=int(p.degrees()[1])
  if d%2==0:continue
  print("odd r",p,flush=True)
  FF=FiniteExtension(Poly({(int(e[1]),):Rational(str(a)) for e,a in p.to_dict().items()},x,domain=QQ).monic())
  Cb,bb=ring('b',FF); rr=FF.generator
  def split(F):
   D={}
   for e,a in F.to_dict().items():
    j,k,v,u,l,w,y=map(int,e);h=D.setdefault((v,u,l,w,y),{})
    h[j,]=h.get((j,),FF.zero)+FF.convert(Rational(str(a)))*rr**k
   return {n:Cb.from_dict(g) for n,g in D.items()}
  ZZ=(0,)*5
  def gd(a,b):
   while b:
    while a and a.degree()>=b.degree():
     a-=b.mul_term(((int(a.degree()-b.degree()),),a.LC/b.LC))
    a,b=b,a
   return a.mul_ground(FF.one/a.LC) if a else a
  bh=reduce(gd,[split(F).get(ZZ,Cb.zero) for F in Fs])
  print("b gcd",bh.degree(),dict(bh),flush=True)
  assert bh.degree()==(1 if LABEL=='first' else 2)
  if bh.degree()>=1:
   result={z:w for z,v in split(G).items() if (w:=v%bh)}
   print("guard nonzero coeffs",list(result),flush=True)
   assert bool(result)==(int(p.degrees()[1])==1 if mode=='qfast' else str(p)=='4*r^3 - 3*r^2 + 2*r - 1')
   if result:
    assert bh.degree()==1
    R2,J,s,q,t,tau=ring('J,s,q,t,tau',FF)
    S={n:R2.from_dict({z:k.get((0,),FF.zero) for z,v in split(F0).items() if (k:=v%bh)}) for n,F0 in F.items()}
    gr=R2.from_dict({z:k.get((0,),FF.zero) for z,k in result.items()})
    def coef(F,j,k):
     return R2.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in F.items() if e[j]==k})
    def subst(F,j,L,M):
     d=F.degree(j); return sum((coef(F,j,i)*M**i*L**(d-i) for i in range(d+1)),R2.zero)
    alt=S[19] if mode!='qintegral' else coef(S[19],2,1)*coef(S[23],2,0)-coef(S[23],2,1)*coef(S[19],2,0)
    a,m=coef(S[15],1,1),coef(S[15],1,0); assert a and alt
    rrj=subst(alt,1,a,-m)
    print('J candidate polynomial degree',rrj.degree(0),flush=True)
    assert rrj and rrj.degree(0)==(6 if mode=='qintegral' else 3)
    CJ,jj=ring('J',FF)
    def one(F):
     assert all(not any(e[1:]) for e in F)
     return CJ.from_dict({(e[0],):a for e,a in F.items()})
    fs=[a,m]+[coef(alt,1,j) for j in range(alt.degree(1)+1)]
    ej=reduce(gd,map(one,fs))
    print('s-free gcd degree',ej.degree(), 'guard remainder zero',not any(one(coef(gr,1,j))%ej for j in range(gr.degree(1)+1)),flush=True)
    assert ej.degree()==0

for mode in ('qfast','tfast','qintegral'):
 F={n:K.from_dict(P) for n,P in O[mode].items()}
 A,B=c(F[17],'J0',1),c(F[17],'J0',0)
 R=A.resultant(B,'b'); print('mode',mode,flush=True)
 test(R,[A,B],GG)
