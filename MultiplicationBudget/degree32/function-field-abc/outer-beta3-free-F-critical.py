from pickle import load,dump
from flint import fmpq_mpoly_ctx, fmpq,ctx
ctx.threads=1
ns,lo,hi,_=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
w,z,d,O,Cram=load(open('/tmp/mf25-outer-free-F-compatible-even-data.pkl','rb'))
names=('b','r','J0','F','t','q');K=fmpq_mpoly_ctx.get(names); b,r,J,F,t,q=K.gens();one=K.constant(1);zero=K.constant(0)
def crt(X):return K.from_dict({e+(0,0,0):fmpq(str(a)) for e,a in X.items()})
W,Z,D=map(crt,(w,z,d))
def norm(N,D):
 if not N:return zero,one
 c=N.gcd(D);assert D
 return N//c,D//c
def plus(x,y):return norm(x[0]*y[1]+x[1]*y[0],x[1]*y[1])
def times(x,y):
 a,b=x;c,d=y;u=a.gcd(d);v=c.gcd(b)
 return (a//u)*(c//v),(b//v)*(d//u)
def scale(x,y):return times(x,(y,one))
Y={k:norm(crt(f),W)for k,f in O.items()};Y.update({k:norm(crt(f),D)for k,f in Cram.items()})
Y.update({k:(x,one) for k,x in zip(names,K.gens())})
def evt(row):
 out=(zero,one)
 for e,c in row.items():
  v=dict(zip(ns,e))
  if any(v[k]for k in ('A','U','nu')):continue
  E=(K.constant(c),one)
  for k,j in v.items():
   if k=='p' or not j:continue
   for i in range(j):E=times(E,Y[k])
  out=plus(out,E)
 return out
def co(row,n,i):
 j=ns.index(n);return {e[:j]+(0,)+e[j+1:]:a for e,a in row.items()if e[j]==i}
def c(P,n,i):
 j=names.index(n);return K.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in P.to_dict().items()if e[j]==i})
def subst(P,n,L,M):
 d=P.degrees()[names.index(n)]
 return sum((c(P,n,i)*M**i*L**(d-i)for i in range(d+1)),zero) if P else zero
def sat(F,G):
 while F and (d:=F.gcd(G)).total_degree()>0:F=F//d
 return F
u=evt(co(lo['prefix'],'u',0));Y['u']=scale(u,K.constant(fmpq(-1,3)))
A1=2*b-6*r+4;V1=evt(co(lo[11],'v',0));Y['v']=norm(-V1[0],A1*V1[1])
Y['s']=scale(evt(lo[7]),-one)
T=hi[15].copy();j=ns.index('t')
for e,a in hi[23].items():
 e=e[:j]+(e[j]+1,)+e[j+1:];T[e]=T.get(e,0)+a
hi[15]={e:a for e,a in T.items()if a}
data={}
for n in (23,19,17,18,15):
 if n in (19,23):T=evt(co(hi[n],'q',1))
 else:T=plus(evt(co(co(hi[n],'q',3),'t',0)),scale(evt(co(hi[n],'t',1)),t))
 assert T[0].degrees()[-1]<=0 and T[1].degrees()[-1]<=0,(n,T[0].degrees())
 data[n]=T[0]
 print(n,T[0].degrees(),T[1].degrees(),len(T[0].to_dict()),flush=True)
G=W*D*A1
U,V=c(data[17],'t',1),c(data[17],'t',0)
print('t loss first J resultant factor degrees',[(p.degrees(),m) for p,m in U.resultant(V,'J0').factor()[1]],flush=True)
G1=U*subst(G,'t',U,-V)
P={n:sat(subst(X,'t',U,-V),G1)for n,X in data.items()if n!=17}
print('solved t residuals',[(n,X.degrees(),len(X.to_dict()))for n,X in P.items()],flush=True)
dump((names,G.to_dict(),Z.to_dict(),{n:X.to_dict() for n,X in data.items()},G1.to_dict(),{n:X.to_dict() for n,X in P.items()},[x.to_dict() for x in Y['s']]),open('/tmp/mf25-outer-free-F-critical.pkl','wb'))
assert data[17].degrees()[2:]==(1,0,1,0) and not P[18].degrees()[3]
def fdeg(F):
 return [(x.degrees()[:2],m) for x,m in F.factor()[1]] if F else None
Z0=Z
S1=P[19].resultant(P[23],'F');S2=P[19].resultant(P[15],'F')
E1=P[18].resultant(S1,'J0');E2=P[18].resultant(S2,'J0')
rnorm=Z0.resultant(E1,'b').gcd(Z0.resultant(E2,'b'))
print('critical deg E/J pair',E1.degrees()[:2],E2.degrees()[:2],'common r support',fdeg(rnorm),flush=True)
XL=sat(D,W); a,m=c(XL,'J0',1),c(XL,'J0',0)
Y0={k:crt(F)for k,F in Cram.items()}
Res=[Z.resultant(subst(X,'J0',a,-m),'b') for X in Y0.values()]
from functools import reduce
Dact=reduce(lambda a,b:a.gcd(b),Res); Dlost=Z.resultant(a,'b').gcd(Z.resultant(m,'b')); Ures=Z.resultant(U.resultant(V,'J0'),'b')
assert sorted(f.degrees()[1] for f,m in Dact.factor()[1])==[2,13,26]
assert sorted(f.degrees()[1] for f,m in Dlost.factor()[1])==[2]
assert sorted(f.degrees()[1] for f,m in Ures.factor()[1])==[5,13]
print('Dloss active J r support',fdeg(Dact),flush=True)
print('Dloss lost J r support',fdeg(Z.resultant(a,'b').gcd(Z.resultant(m,'b'))),flush=True)
print('t loss r support',fdeg(Z.resultant(U.resultant(V,'J0'),'b')),flush=True)
from itertools import combinations
RS=[P[18].resultant(P[i].resultant(P[j],'F'),'J0') for i,j in combinations((19,23,15),2)]
ZB=reduce(lambda a,b:a.gcd(b),[Z.resultant(E,'b') for E in RS if E])
assert sorted(f.degrees()[1] for f,m in ZB.factor()[1])==[1,2,5,13,26,30]
print('all pair r support',[(str(x) if x.degrees()[1]<14 else x.degrees()[1],m) for x,m in ZB.factor()[1]],flush=True)
print('Dloss r odd factors',[(str(x),m) for x,m in reduce(lambda a,b:a.gcd(b),Res).factor()[1] if x.degrees()[1]%2],flush=True)
print('tloss r odd factors',[(str(x),m) for x,m in Z.resultant(U.resultant(V,'J0'),'b').factor()[1] if x.degrees()[1]%2],flush=True)
from sympy import Rational,Symbol,CRootOf,QQ
from sympy.polys.rings import ring
rrsym=Symbol('r')
def check(tag,proof,R,tests,guard):
 for f,m in R.factor()[1]:
  dr=f.degrees()[1]
  if dr%2==0:continue
  fr=sum(Rational(str(v))*rrsym**int(e[1]) for e,v in f.to_dict().items())
  rt=CRootOf(fr,0); C=QQ if rt.is_Rational else QQ.algebraic_field(rt); rv=C.from_sympy(rt)
  B,vb=ring('b',C)
  xp=[C.one]
  for i in range(max(int(X.degrees()[1]) for X in (Z,*proof,*tests,guard) if X)):xp.append(xp[-1]*rv)
  def sb(X):
   out={}
   for e,v in X.to_dict().items():
    h,d,*j=map(int,e); cc=out.setdefault(tuple(j),{})
    cc[h,]=cc.get((h,),C.zero)+C.convert(QQ(str(v)))*xp[d]
   return {n:B.from_dict(T) for n,T in out.items()}
  zero=(0,0,0,0)
  c=reduce(lambda a,b:a.gcd(b),[sb(X).get(zero,B.zero) for X in [Z]+proof])
  assert c and c.degree()==1
  print(tag,'odd r',int(dr),'b gcd',c.degree(),'b factors',[p.degree() for p,_ in c.factor_list()[1]],flush=True)
  for ff,m in c.factor_list()[1]:
   ff=ff.monic()
   gs={n:x%ff for n,x in sb(guard).items()}
   print(' odd b degree',ff.degree(),'guard coefficients nonzero', [n for n,X in gs.items() if X],flush=True)
   surviving=any(gs.values())
   assert surviving==(dr==5 and tag in ('tloss','critical'))
   if not surviving:continue
   Q,j,ffree=ring('j,f',C)
   def toq(X):
    y={}
    for (i,j,t,q),a in sb(X).items():
     assert not t and not q
     z=(a%ff).get((0,),C.zero)
     if z:y[i,j]=z
    return Q.from_dict(y)
   Lq=[toq(X) for X in tests]
   Gr=toq(guard)
   print('remaining test degrees',[U.degrees() for U in Lq],'guard degrees',Gr.degrees(),flush=True)
   vals=[X for X in Lq if X and X.degree(ffree)<=0]
   if vals:
    # Embed all available f-independent constraints as univariate J polynomials.
    J,j=ring('j',C)
    def cv(p):return J.from_dict({(e[0],):v for e,v in p.items() if e[1]==0})
    gcd=reduce(lambda a,b:a.gcd(b),map(cv,vals))
    print(' J gcd',gcd.degree(),'guard coefficients after J gcd', [i for i in range(int(Gr.degree(ffree))+1) if cv(Q.from_dict({(j,0):v for (j,k),v in Gr.items()if k==i}))%gcd],flush=True)
    assert gcd.degree()==1
    if tag=='critical':
     assert all(not(cv(Q.from_dict({(j,0):v for (j,k),v in Gr.items() if k==i}))%gcd) for i in range(int(Gr.degree(ffree))+1))
    if tag=='tloss' and dr==5:
     assert Lq[2].degree(ffree)==Lq[3].degree(ffree)==1
     def Fc(X,k):return cv(Q.from_dict({(j,0):v for (j,h),v in X.items() if k==h}))%gcd
     assert Fc(Lq[2],0) and Fc(Lq[3],1) and not Fc(Lq[3],0)
     for Z0 in Lq[2:]:
      print('t-loss quintic remaining F terms',[(int(n),bool(cv(Q.from_dict({(j,0):v for (j,k),v in Z0.items() if k==n}))%gcd)) for n in range(int(Z0.degree(ffree))+1)],flush=True)
check('Dloss',[subst(X,'J0',a,-m) for X in Y0.values()],reduce(lambda a,b:a.gcd(b),Res),[],a*subst(W*A1,'J0',a,-m))
check('tloss',[U.resultant(V,'J0')],Z.resultant(U.resultant(V,'J0'),'b'),[U,V,data[19],data[23]],G)
check('critical',RS,ZB,[P[18],S1,S2,P[19],P[23],P[15]],G1)
print('A1-drop rational b,r W',c(subst(W,'r',one,K.constant(fmpq(2,3))),'b',0),flush=True)
print('A1-drop rational b,r D',c(subst(D,'r',one,K.constant(fmpq(2,3))),'b',0),flush=True)
