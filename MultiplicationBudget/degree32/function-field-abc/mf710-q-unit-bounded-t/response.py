import sys,pickle
from pathlib import Path
from sympy import symbols,expand,Matrix,factor,cancel,Rational
scope=Path(sys.argv[1])
source=(scope/'mf693-fast-q-frozen-source/low-jacobian.py').read_text()
source=source.replace("p0=Path(__file__).with_name('high.py')",f"p0=Path({str(scope/'mf693-fast-q-frozen-source/high.py')!r})")
source=source.replace('Out[n]=expand(sum(l0))','Out[n]=expand(sum(c*prod(x**j for x,j in zip(vs,e)) for e,c in out.items() if e[-1]==0))')
l={'__file__':str(scope/'mf693-fast-q-frozen-source/high.py')}
exec(source,l)
A,R,P,K,I,J,V,D,W,S,La,Kap,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
H,_,_,_,ys=pickle.load(open('fast-q-exact-high.pkl','rb'))
lo=l['Out']; F,G=ys[2],ys[5]
Z=symbols('Z')
late={**{z:0 for n,z in ys.items() if n not in (2,3,5)},Kap:0}
high={n:p.subs(late,simultaneous=True) for n,p in H.items()}
low={n:p.subs(late,simultaneous=True) for n,p in lo.items()}
a0=(3*S-20*W)/64
closed={A:a0,R:0,P:0,K:0,I:0,J:0,V:0,D:0,La:0,F:0,G:0,Z:0}
at=lambda p:cancel(p.subs(closed,simultaneous=True))
for n,row in high.items(): print('HIGH_BASE',n,at(row),flush=True)
for n,row in low.items(): print('LOW_BASE',n,at(row),flush=True)
rows=[high[j] for j in (17,18,19)]+[low[j] for j in (5,6,3,7)]+[low[10]-Z*low[9]]
unk=(A,R,K,I,J,V,D,La)
Jac=Matrix([[at(r.diff(t)) for t in unk] for r in rows])
assert cancel(Jac.det()+884736*B**5*U)==0
print('Q_UNIT_DET',factor(Jac.det()),flush=True)
assert all(at(row)==0 for row in high.values()) and all(at(row)==0 for row in low.values())
u0=pickle.load(open('fast-q-exact-low.pkl','rb'))
nofreeze={**late,F:0,G:0,D:0,V:0,La:0,K:P*U/4,J:R*U/8}
for n in (17,19,23):
    assert cancel(H[n].subs(nofreeze,simultaneous=True))==0
assert cancel((H[15]-U*H[18]/2).subs(nofreeze,simultaneous=True))==0
f0=[u0[6],u0[10],H[18].subs(nofreeze,simultaneous=True)]
assert all(at(r)==0 for r in f0)
j0=Matrix([[at(r.diff(t)) for t in (R,I,A)] for r in f0])
assert cancel(j0.det()-768*B**2)==0
src=Matrix([[at(r.diff(t)) for t in (F,G,Z)] for r in rows])
resp=-Jac.inv(method='DM')*src
raw=Matrix([[at(high[23].diff(t)) for t in (F,G,Z)]])
dr=Matrix([[at(high[23].diff(t)) for t in unk]])
got=tuple(map(factor,raw+dr*resp))
assert all(cancel(a-b)==0 for a,b in zip(got,(7*U/12,-Rational(2,3),0)))
print('Q_UNIT_EXACT_SOURCE_AFTER_RECOVERY',got,'BASE_JAC',factor(j0.det()),flush=True)
