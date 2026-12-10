import sys,pickle
from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,S,La,Kap,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
q,t,Z=symbols('q t Z')
raw,_,_,_,ys=pickle.load(open('fast-q-exact-high.pkl','rb'))
source=(scope/'mf693-fast-q-frozen-source/low-jacobian.py').read_text()
source=source.replace("p0=Path(__file__).with_name('high.py')",f"p0=Path({str(scope/'mf693-fast-q-frozen-source/high.py')!r})")
source=source.replace('Out[n]=expand(sum(l0))','Out[n]=expand(sum(c*prod(x**j for x,j in zip(vs,e)) for e,c in out.items() if sum(e)-e[7]-e[6]-e[0]<=3))')
env={'__file__':str(scope/'mf693-fast-q-frozen-source/high.py')}
exec(source,env)
F,G=ys[2],ys[5]
late={v:0 for n,v in ys.items() if n not in (2,3,5)};late[Kap]=0
H={}
for n,r in raw.items():
    base=3 if n in (17,18,15) else 1
    z=[]
    for (a,b),c in Poly(r,W,S).terms():
        assert base-a-3*b>=0,(n,a,b)
        z.append(c*q**(base-a-3*b)*t**b)
    H[n]=expand(sum(z).subs(late,simultaneous=True))
low={n:p.subs(late,simultaneous=True) for n,p in env['Out'].items()}
base={P:0,q:0,R:0,K:0,I:0,J:0,t:0,La:0}
qv=H[23].subs(base,simultaneous=True)
v0=cancel(-qv.subs(V,0)/qv.diff(V))
print('MF750_LUNIT_EXACT_BASE_V',factor(v0),flush=True)
base[V]=v0
def at(y):return cancel(y.subs(base,simultaneous=True))
piv=[low[6],H[19],low[10]-Z*low[9],low[3],H[23],H[18],H[17]]
unk=(R,K,I,J,V,t,La)
for n,row in [(f'piv{k}',r) for k,r in enumerate(piv)]+[('h15',H[15])]:
 print('MF750_LUNIT_ORIGIN',n,factor(at(row)),flush=True)
M=Matrix([[at(r.diff(v)) for v in unk] for r in piv])
S=Matrix([[at(r.diff(p)) for p in (P,q)] for r in piv])
resp=-M.inv(method='DM')*S
r15=H[15]
grad=Matrix([[at(r15.diff(v)) for v in unk]])
raw=Matrix([[at(r15.diff(p)) for p in (P,q)]])
print('MF750_LUNIT_ALL_PARAMS_FIRST_LAMBDA',tuple(map(factor,resp[-1,:])),flush=True)
print('MF750_LUNIT_ALL_PARAMS_FIRST_H15',tuple(map(factor,raw+grad*resp)),flush=True)
unforce={D:0,V:0,La:0,F:0,G:0,K:U*P/4,J:U*R/8}
for r in [H[17],H[19],H[23],H[15]-U*H[18]/2,low[5],low[9],low[11],low[3]-U*low[6]/8,low[7]-U*low[10]/4]:
 assert cancel(r.subs(unforce,simultaneous=True))==0
rows=[r.subs(unforce,simultaneous=True) for r in [low[6],low[10],H[18]]]
at0={P:0,q:0,R:0,I:0,t:0}
j0=Matrix([[cancel(r.diff(v).subs(at0,simultaneous=True)) for v in [R,I,t]] for r in rows])
assert cancel(j0.det()+36*B**2)==0
print('MF751_LUNIT_EXACT_UNFORCED_BASE',factor(j0.det()),flush=True)
# Retain arbitrary A,F,G,Z for this cubic-boundary calculation.
e=symbols('ee')
args={P:e*P,q:e*q,**{x:base[x]+e*v for x,v in zip(unk,resp*Matrix([P,q]))}}
def Q2(r):return factor(expand(r.subs(args,simultaneous=True)).coeff(e,2))
j2=-M.inv(method='DM')*Matrix([Q2(r) for r in piv])
for name,r in [('h15',H[15]),('l11',low[11]),('l9',low[9]),('l7',low[7]),('l5',low[5])]:
 z=factor(Q2(r)+sum(at(r.diff(v))*j for v,j in zip(unk,j2)))
 if name=='h15':assert cancel(z-40*D*(3*(P-q)**2+q*q))==0
 print('MF751_LUNIT_EXACT_SECOND',name,z,flush=True)
print('MF751_LUNIT_EXACT_SECOND lambda',factor(j2[-1]),flush=True)

assert cancel(j2[-1])==0
print('MF752_LUNIT_FULL_EARLY_QUADRATICS_CERTIFIED',flush=True)
