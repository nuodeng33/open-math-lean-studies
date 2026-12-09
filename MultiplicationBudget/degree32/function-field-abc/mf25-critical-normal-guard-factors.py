"""Factor the first exact linear-pivot constraint before resultant computation."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
D=fmpq_mpoly_ctx.get(('b','r','q'))
B=fmpq_mpoly_ctx.get(('b','r'))
gd,pp0,pp1,rr,_=load(open('/tmp/mf25-critical-prefix-project-exact-rows.pkl','rb'))
def z(d):return D.from_dict({tuple(map(int,k[:3])):c for k,c in d.items()})
def toB(h):return B.from_dict({k[:2]:a for k,a in h.to_dict().items() if not k[2]})
def coef(A,i):return B.from_dict({k[:2]:v for k,v in A.to_dict().items() if k[2]==i})
def sat(f,g):
 while f and (h:=f.gcd(g)).total_degree()>0:f=f//h
 return f
Q={n:z(d) for n,d in rr.items()}; U=Q[23]; b0,b1=coef(U,0),coef(U,1)
g=toB(z(gd)*z(pp1))*b1
V={}
for n,f in Q.items():
 if n==23:continue
 deg=f.degrees()[2]
 V[n]=sat(sum((coef(f,i)*(-b0)**i*b1**(deg-i) for i in range(deg+1)),B.constant(0)),g)
C=V.pop(19)
J=load(open('/tmp/mf25-critical-prefix-project-exact-rows.pkl','rb'))
D5=fmpq_mpoly_ctx.get(('b','r','q','t','F'))
g0,u0,u1,_,raw=J
def cv(d):return D5.from_dict(d)
def fcoef(x,j):return D5.from_dict({k[:4]+(0,):v for k,v in x.to_dict().items() if k[4]==j})
def drop(x):return D.from_dict({k[:3]:v for k,v in x.to_dict().items()})
for i,x in raw.items():
 H=cv(u1)*fcoef(cv(x),0)-cv(u0)*fcoef(cv(x),1)
 U=drop(H)//Q[i]
 fs=U.factor()[1]
 print('F clearing',i,[(p.degrees(),m,str(p) if p.total_degree()<5 else '') for p,m in fs],flush=True)
 dump([(p.to_dict(),m) for p,m in fs],open(f'/tmp/mf25-critical-normal-Fguard-{i}.pkl','wb'))
for i,f in Q.items():
 if i==23:continue
 deg=f.degrees()[2]
 H=sum((coef(f,j)*(-b0)**j*b1**(deg-j) for j in range(deg+1)),B.constant(0))
 U=H//(C if i==19 else V[i])
 fs=U.factor()[1]
 print('q clearing',i,[(p.degrees(),m,str(p) if p.total_degree()<5 else '') for p,m in fs],flush=True)
 dump([(p.to_dict(),m) for p,m in fs],open(f'/tmp/mf25-critical-normal-qguard-{i}.pkl','wb'))
