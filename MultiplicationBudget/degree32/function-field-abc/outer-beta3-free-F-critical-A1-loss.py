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
A1=(6-4*r)*b+3*r*r-4*r+1;V1=evt(co(lo[3],'v',0));Y['v']=norm(-V1[0],A1*V1[1])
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
def br(F):
 return c(subst(F,'r',one,K.constant(fmpq(2,3))),'b',0)
Df=br(D);piv=c(Df,'J0',1);m=c(Df,'J0',0)
assert piv and br(W) and br(A1) and not br(Z)
Drem=[bool(subst(br(crt(VV)),'J0',piv,-m)) for VV in Cram.values()]
assert any(Drem)
print('D-loss Cramer remainders',Drem,flush=True)
from sympy import symbols,sympify,groebner,QQ,Rational
Js,Fs,ts,w,ta=symbols('J0 F t guard tau')
def sp(F):
 res=0
 for e,a in br(F).to_dict().items():
  assert not any(e[i] for i in (0,1,5))
  j,f,t=map(int,e[2:5])
  res+=Rational(str(a))*Js**j*Fs**f*ts**t
 return res
gf=sp(G)*ts
eq=[sp(V) for V in data.values()]
E=groebner(eq+[w*gf-1],w,ts,Js,Fs,domain=QQ)
print('A1-loss critical high ideal degrees',len(E),'unit',E.contains(Rational(1)),flush=True)
assert E.contains(Rational(1))
