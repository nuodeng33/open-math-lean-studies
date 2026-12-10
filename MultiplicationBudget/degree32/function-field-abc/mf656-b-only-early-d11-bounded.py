from pathlib import Path
from sympy import Poly, expand, symbols
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text()
exec(s[:s.index('for key,reg in regs:\n    for label')])
Db=P(x**12+b)
Ob=P(J*x)
Eb=P(a*x**10+l*x**6+i*x**2)
Vb=P(v*x**3)
Qb,Zb=P(x**32).div(Db)
Qob,Zob=(-Ob*Qb).div(Db)
Qeb,Zeb=(-Eb*Qb).div(Db)
assert Zob.nth(9)==2*J*b and Zeb.nth(10)==2*b*i
M0=(-Ob*Qeb-Eb*Qob-Vb*Qb).rem(Db)
assert [expand(M0.nth(n)) for n in (11,7,3)]==[2*J*i+2*b*v,-4*J*a*b,-4*J*b*l]
print('actual low R9/R10 and three mixed rows verified',flush=True)

# At j=1+e use ord(d3,d7,d11)=1+e, ord(d2,d6,d10)=e,
# ord(d9)=1+2e; later-than-baseline inputs d3,d7,d2,d6 vanish
# in the initial amplitude. q,t are integral but their residues are free.
data={2:(a,0,1),3:(h,1,1),4:(p,0,0),6:(l,0,1),7:(k,1,1),
      8:(r,0,0),9:(v,1,2),10:(i,0,1),11:(J,1,1),12:(b,0,0)}
weights={d[n]:v0 for n,v0 in data.items()}
weights.update({Y[n]:(symbols('Y'+str(n)),n,0) for n in range(2,13)})
F=H[23].subs(d[5],D7exact)
A=0
for powers,co in Poly(F,*weights).terms():
    c=sum(w[1]*n for w,n in zip(weights.values(),powers))
    u=sum(w[2]*n for w,n in zip(weights.values(),powers))
    ends=(c-1,c-1+2*(u-2))
    assert min(ends)>=0,(powers,ends)
    if ends==(0,0):
        for w,n in zip(weights.values(),powers):co*=w[0]**n
        A+=co
assert expand(A.subs({p:0,r:0,h:0,k:0,a:0,l:0},simultaneous=True))==2*v
print('bounded actual H23 at j+e gives 2 v, no omitted frozen term',flush=True)
print('MF25_EARLIEST_D11_B_ONLY_BOUNDED_EMPTY_656_OK')
