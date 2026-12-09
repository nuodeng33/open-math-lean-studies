from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,G,O=load(open('/tmp/mf25-beta3-first-unbounded-normal-scout.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns); g=K.from_dict(G); H=K.from_dict(O['critical'][17]); ti=ns.index('t')
def c(F,i,j):
 return K.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in F.to_dict().items() if e[i]==j})
A,B=c(H,ti,1),c(H,ti,0)
print('lost t17 two equations',A,B)
E=A.resultant(B,'J0')
print('J resultant',[(str(f),m) for f,m in E.factor()[1]])
for f,m in E.factor()[1]:
 ij=ns.index('J0')
 for V in (A,B):
  L,M=c(V,ij,1),c(V,ij,0)
  if L%f:
   n=g.degrees()[ij]
   ev=sum((c(g,ij,j)*(-M)**j*L**(n-j) for j in range(n+1)),K.constant(0))
   print('factor',str(f),'guard at generic J root',ev%f==0)
   break
 else: print('factor',str(f),'both slopes vanish', [c(V,ij,0)%f==0 for V in (A,B)])
# Restrict to the remaining projected curve with b polynomial in r.
b,r,J,s,q,t,tau=K.gens(); bj=ns.index('b'); jj=ns.index('J0'); sj=ns.index('s')
def sub(F,i,L,M):
 n=F.degrees()[i]
 return sum((c(F,i,d)*M**d*L**(n-d) for d in range(n+1)),K.constant(0))
def sat(F,D):
 while F and (h:=F.gcd(D)).total_degree()>0:F=F//h
 return F
def evb(F):return sub(F,bj,K.constant(1),(-3*r**2+6*r-1)/4) if F else F
Ab=evb(A); Bl=evb(B); L=c(Ab,jj,1); M=-c(Ab,jj,0); assert L
assert not sub(Bl,jj,L,M)
def evJ(F):return sub(evb(F),jj,L,M) if F else F
U=L*evJ(g)
T={n:sat(evJ(K.from_dict(F)),U) for n,F in O['critical'].items() if n!=17}
for n,F in T.items():print('reconstructed',n,F.degrees(),len(F.to_dict()))
V=c(T[23],sj,1); N=-c(T[23],sj,0)
assert V and V.gcd(N).total_degree()==0
print('s slope support', [(f.degrees(),m) for f,m in V.factor()[1]])
if V:
 Z=V*sub(U,sj,V,N)
 Y={n:sat(sub(F,sj,V,N),Z) for n,F in T.items() if n!=23}
 for n,F in Y.items(): print('after s',n,F.degrees(),len(F.to_dict()))
 assert Y[19] and not Y['freeze0']
 print('after s, r-only residual degree', Y[19].degrees()[1],flush=True)
from functools import reduce
cs=[c(F,jj,n) for F in (A,B) for n in (0,1)]
# The intersection of the two (b,r) curves and all points losing the A pivot.
for f,m in E.factor()[1]:
 print('curve',f.degrees(),'b-resultant w A slope',[(z.degrees()[1],v,str(z)) for z,v in f.resultant(cs[1],'b').factor()[1]],flush=True)
print('J-free necessary r support',[(str(f),m) for f,m in reduce(lambda x,y:x.gcd(y),[cs[0].resultant(F,'b') for F in cs[1:]]).factor()[1]],flush=True)
print('loss of s after rational linear-curve J substitution', [(str(f),m) for f,m in V.gcd(N).factor()[1]],flush=True)
for f,m in E.factor()[1]:
 Z=f.resultant(cs[1],'b').gcd(f.resultant(cs[0],'b'))
 print('A identically zero along r',[(str(p),m) for p,m in Z.factor()[1]],flush=True)
# On the nonlinear curve, where the A-slope is nonzero, G after J substitution
# vanishes identically as a polynomial in s, which is stronger than generic point exclusion.
blinear=4*b+3*r**2-6*r+1
nonlinear=36*b**2*r**2-108*b**2*r+96*b**2-120*b*r**3+360*b*r**2-336*b*r+80*b+3*r**5+96*r**4-286*r**3+292*r**2-117*r+16
assert set((str(f),m) for f,m in E.factor()[1])=={(str(blinear),1),(str(nonlinear),1)}
for f,m in E.factor()[1]:
 x=sub(g,jj,cs[1],-cs[0])
 assert (x%f==0)==(f==nonlinear)
 print('nonlinear global remainder', bool(x%f==0),flush=True)
from sympy import Symbol,CRootOf
from sympy.polys.domains import QQ
from sympy.polys.rings import ring
rx=Symbol('r')
for f,m in E.factor()[1]:
 Rpoly=f.resultant(cs[1],'b').gcd(f.resultant(cs[0],'b'))
 expected = {(str(4*r**3-3*r**2+2*r-1),1)} if f==blinear else {(str(r+16),1),(str(3*r**3-6*r**2+9*r-4),2)}
 assert set((str(p),m) for p,m in Rpoly.factor()[1])==expected
 for p,m in Rpoly.factor()[1]:
  rp=sum(QQ.to_sympy(QQ(str(a)))*rx**int(e[1]) for e,a in p.to_dict().items())
  root=CRootOf(rp,0); FQ=QQ if root.is_Rational else QQ.algebraic_field(root)
  Vb,bb=ring('b',FQ); rr=FQ.from_sympy(root)
  def spec(F):
   out={}
   for e,a in F.to_dict().items():
    assert not any(e[2:])
    j,k=map(int,e[:2]); out[j,]=out.get((j,),FQ.zero)+FQ.convert(QQ(str(a)))*rr**k
   return Vb.from_dict(out)
  bh=reduce(lambda x,y:x.gcd(y),map(spec,(f,cs[0],cs[1]))).monic()
  print('special',rp,'b gcd',bh.as_expr(),flush=True)
  print('B coeff divisibility', [spec(F)%bh==0 for F in cs[2:]],flush=True)
  assert bh.degree()==1
  bb0=-bh.get((0,),FQ.zero)
  Vjs,jv,sv=ring('j,s',FQ)
  def spec_full(F):
   out={}
   for e,a in F.to_dict().items():
    assert not any(e[4:])
    j,k,ell,u=map(int,e[:4]); key=(ell,u)
    out[key]=out.get(key,FQ.zero)+FQ.convert(QQ(str(a)))*rr**k*bb0**j
   return Vjs.from_dict(out)
  vs=[spec(F)%bh for F in cs[2:]]
  if not vs[1]:
   assert not vs[0]
   print('J free, guard zero',not spec_full(g),flush=True)
   assert not spec_full(g)
   continue
  j0=-vs[0].get((0,),FQ.zero)/vs[1].get((0,),FQ.zero)
  def evj(F):
   S=spec_full(F); out={}
   for (x,y),k in S.items(): out[0,y]=out.get((0,y),FQ.zero)+j0**x*k
   return Vjs.from_dict(out)
  g0=evj(g)
  P19=evj(K.from_dict(O['critical'][19])); P23=evj(K.from_dict(O['critical'][23]))
  print('fixed J guard, P19,P23 s degrees',*[F.degree(sv) for F in (g0,P19,P23)],flush=True)
  assert not g0 or P19 or P23
