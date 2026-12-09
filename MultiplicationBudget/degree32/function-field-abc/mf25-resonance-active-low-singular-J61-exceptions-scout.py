"""Check the candidate W-unit J61 branches at a good split residue."""
from flint import ctx,fmpz_mod_poly_ctx,fmpz_mod_mpoly_ctx
from pickle import load
ctx.threads=1
p=65537;root=13283
rr,s,H=load(open('/tmp/mf25-resonance-active-low-singular-J61-high.pkl','rb'))
P=fmpz_mod_poly_ctx(p);K=fmpz_mod_mpoly_ctx.get(('J','g','q','t'),p)
def mp(x):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
r=P([mp(x) for x in rr]);assert r(root)==0 and r.derivative()(root)!=0
Y={n:K.from_dict({k:int(P([mp(u) for u in c])(root)) for k,c in D.items()}) for n,D in H.items()}
def co(x,j,w):return K.from_dict({v[:j]+(0,)+v[j+1:]:a for v,a in x.to_dict().items() if v[j]==w})
def subst(x,j,c):
 d={}
 for v,a in x.to_dict().items():
  k=v[:j]+(0,)+v[j+1:];d[k]=d.get(k,0)+int(a)*pow(c,v[j],p)
 return K.from_dict(d)
def const(x):return int(x.to_dict().get((0,0,0,0),0))
T,T0=co(Y[17],3,1),co(Y[17],3,0)
assert T.degrees()==(1,0,0,0)
jc=(-const(co(T,0,0))*pow(const(co(T,0,1)),-1,p))%p
V=subst(T0,0,jc)
A,B=[subst(co(Y[n],1,1),0,jc) for n in (23,19)]
print('t loss: J, q intercept degrees and slopes gcd',jc,V.degrees(),V.gcd(A).gcd(B).degrees(),flush=True)
U,U0=co(Y[23],1,1),co(Y[23],1,0)
print('g loss two initial rows',U.degrees(),U0.degrees(),'gcd',U.gcd(U0).degrees(),flush=True)
a,b=co(U,2,1),co(U,2,0)
R=U.resultant(U0,'q')
print('g loss J norm factors',[(x.degrees(),m,str(x)) for x,m in R.factor()[1]],flush=True)
for f,e in R.factor()[1]:
 if f.degrees()[0]!=1:continue
 at=(-const(co(f,0,0))*pow(const(co(f,0,1)),-1,p))%p
 Q0=subst(U0,0,at);Q1=subst(U,0,at);Q=Q0.gcd(Q1)
 jT=subst(T,0,at)
 Z18=T*co(Y[18],3,0)-T0*co(Y[18],3,1)
 slopes=[subst(co(y,1,1),0,at) for y in (Y[19],Z18)]
 qg=Q
 for u in slopes:qg=qg.gcd(u)
 print('g loss J fibre',at,'q-gcd',str(Q),'T unit',bool(jT),'all g slopes zero support',str(qg),flush=True)
assert V.degrees()[2]==3 and V.gcd(A).gcd(B).total_degree()==0
assert R.degrees()==(2,0,0,0)
assert R.gcd(a).total_degree()==0
print('q coefficient of vanished high23 g slope is unit at every J norm root',flush=True)
def clear(z):
 qd=z.degrees()[2]
 return sum((co(z,2,k)*(-b)**k*a**(qd-k) for k in range(qd+1)),K.constant(0))
Z18=T*co(Y[18],3,0)-T0*co(Y[18],3,1)
J1=clear(co(Y[19],1,1))
J2=clear(co(Z18,1,1))
assert R.gcd(J1).gcd(J2).total_degree()==0
print('norm versus other free-a slopes after q substitution: coprime',flush=True)
# Unit pivots: the *unreduced* high19 q/g cross combination is
# degree-four at most by bidegree (2,2), and attains it at this prime.
def pair(x,y,j):
 return co(x,j,1)*co(y,j,0)-co(x,j,0)*co(y,j,1)
B0=pair(Y[23],Y[19],1);B1=pair(Y[23],Z18,1)
assert B0.total_degree()==4 and B0.gcd(B1).total_degree()==0
print('unit pivot chart: preserved total degree 4, raw resultants coprime',flush=True)
