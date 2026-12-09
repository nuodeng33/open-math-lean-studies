"""Guarded modular q,t elimination scout; never use as characteristic-zero parity."""
from flint import fmpz_mod_mpoly_ctx,ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
p,A,U,F,nu=map(int,argv[1:6])
var,W,D0,hi,D=load(open('/tmp/mf25-resonance-regular-project.pkl','rb'))
names=('b','r','J0','rho','q','t')
Q=fmpz_mod_mpoly_ctx.get(names,p)
one=Q.constant(1)
def read(z):
 h={}
 for k,a in z.items():
  u=dict(zip(var,k))
  x=tuple(u[j] for j in names)
  a=int(a.numerator)*pow(int(a.denominator),-1,p)%p
  a=a*pow(A,u['A'],p)*pow(U,u['U'],p)*pow(nu,u['nu'],p)
  h[x]=(h.get(x,0)+a)%p
 return Q.from_dict(h)
def pcoef(z,name,k):
 j=names.index(name)
 return Q.from_dict({v[:j]+(0,)+v[j+1:]:c for v,c in z.to_dict().items() if v[j]==k})
def sat(z,g):
 while z and (q:=z.gcd(g)).total_degree()>0:z=z//q
 return z
def put(z,name,b,a):
 d=z.degrees()[names.index(name)]
 if d==-1:return z
 return sum((pcoef(z,name,k)*(-b)**k*a**(d-k) for k in range(d+1)),Q.constant(0))
guard=read(W)*read(D0)*Q.gens()[2]
Y={n:read(z) for n,z in hi.items() if n!='freezeF'}
Y['freezeF']=read(hi['freezeF'])-F*read(D)
a=pcoef(Y[23],'q',1);b=pcoef(Y[23],'q',0)
assert a
print('q23 pivot',a.degrees(),'joint gcd',a.gcd(b).degrees(),flush=True)
Z={n:sat(put(v,'q',b,a),guard*a) for n,v in Y.items() if n!=23}
c=pcoef(Z[17],'t',1);d=pcoef(Z[17],'t',0)
assert c
print('t17 pivot',c.degrees(),'joint gcd',c.gcd(d).degrees(),flush=True)
J={n:sat(put(v,'t',d,c),guard*a*c) for n,v in Z.items() if n!=17}
print('projected rows',[(j,v.degrees(),len(v.to_dict())) for j,v in J.items()],flush=True)
for i,a0 in J.items():
 f=a0.factor()[1]
 print(i,'factor profile',[(t.degrees(),m) for t,m in f],flush=True)
dump((tuple(names[:4]),{j:v.to_dict() for j,v in J.items()},(guard*a*c).to_dict()),
 open(f'/tmp/mf25-resonance-qt-scout-{p}.pkl','wb'))
