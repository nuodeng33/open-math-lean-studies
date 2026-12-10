from pathlib import Path
s=Path('outer-beta3-early-even-p0-fast-t.py').read_text().split('S={p:0',1)[0]
s=s.replace('[(17,(3,0)),(15,(3,1)),(23,(3,1)),(19,(3,1))]', '[(17,(3,0)),(18,(0,1)),(15,(3,1)),(23,(3,1)),(19,(3,1))]')
exec(s)
from sympy import groebner,QQ
a0={p:0,r:1,J0:0,A:0,F:0,h:6*b*k,i:a/3-2*b*l,U:1,u:a*(1-12*b*k)}
def zp(X):
 return expand(X.subs(a0,simultaneous=True))
low=[zp(expr(lo[n])) for n in (5,6,7,11,3,'prefix')]+[zp(expr(R10))]
high=[zp(sum(z*q**mon[0]*t**mon[1] for (n,mon),z in out.items() if n==j)) for j in (17,18,23,19,15)]
print('no J0 bounded r-unit necessary low',low,flush=True)
print('no J0 bounded r-unit necessary high',high,flush=True)
for choice in (a,l):
 F0=[expand(z.subs(choice,1)) for z in low+high]
 K=groebner(F0,b,k,v,q,t,(l if choice==a else a),domain=QQ,order='grevlex')
 print('no J0 bounded r-unit',choice,'basis length',len(K),'unit',list(K)==[1],'dim0',K.is_zero_dimensional,flush=True)
 assert list(K)==[1]
print("EARLY_EVEN_R_UNIT_J0_ZERO_ALL_RATES",flush=True)
