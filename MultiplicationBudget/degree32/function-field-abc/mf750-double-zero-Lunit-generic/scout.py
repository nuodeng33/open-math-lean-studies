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
assert cancel(v0-3*D)==0
assert all(at(r)==0 for r in piv+[H[15]])
assert all(cancel(x)==0 for x in resp[-1,:])
assert all(cancel(x)==0 for x in raw+grad*resp)
z0={A:0,F:0,G:0,Z:0}
M0=M.subs(z0,simultaneous=True)
assert cancel(M0.det()-648*B**3*(40*D-U))==0
s0=S.subs(z0,simultaneous=True)
i0=M0.inv(method='DM')
v1=list(map(factor,-i0*s0*Matrix([P,q])))
eps=symbols('ep')
arg={A:0,F:0,G:0,Z:0,P:eps*P,q:eps*q,**{v:base[v]+eps*z for v,z in zip(unk,v1)}}
jet=lambda row:factor(expand(row.subs(arg,simultaneous=True)).coeff(eps,2))
v2=-i0*Matrix([jet(r) for r in piv])
h2=factor(jet(H[15])+(grad.subs(z0,simultaneous=True)*v2)[0])
assert cancel(h2-40*D*(3*(P-q)**2+q*q))==0
print('MF750_LUNIT_ARBITRARY_AXIS_AND_QUADRATIC_CERTIFIED',factor(M0.det()),h2,flush=True)
