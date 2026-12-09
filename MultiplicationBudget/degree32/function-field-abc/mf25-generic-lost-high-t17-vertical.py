from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,Q,E,R,GG=load(open('/tmp/mf25-generic-lost-high-t17-scout.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns)
v=ns.index('q');f=K.from_dict(Q[17])
def c(P,i):return K.from_dict({e[:v]+(0,)+e[v+1:]:w for e,w in P.to_dict().items()if e[v]==i})
F=[c(f,i)for i in range(4)]
for j,P in enumerate(F):print(j,[(str(g),m)for g,m in P.factor()[1]]if P else 'zero',flush=True)
for name,F0 in {**Q,'joint_t':E,'gg':GG}.items():
 Z=K.from_dict(F0)
 print(name,'r=0',all(e[1]>0 for e in Z.to_dict()),'b=-1/4',Z.subs({'b':-1/4}) if False else '',flush=True)
r,b=K.gens()[1],K.gens()[0]
C=4*r**3-3*r**2+2*r-1
B=(-3*r*r+6*r-1)/4
assert c(f,0).gcd(c(f,3)).total_degree()>=2
j=K.gens()
for name,Z0 in {**Q,'joint_t':E,'gg':GG}.items():
 Z=K.from_dict(Z0).compose(B,*j[1:])%C
 print('cubic vertical',name,'surviving terms',len(Z.to_dict()),'degree q',Z.degrees()[v]if Z else None,flush=True)
