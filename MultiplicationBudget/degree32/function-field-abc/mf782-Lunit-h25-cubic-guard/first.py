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
source=source.replace('Out[n]=expand(sum(l0))','Out[n]=expand(sum(c*prod(x**j for x,j in zip(vs,e)) for e,c in out.items()))')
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

X=(R,K,I,J,V,t)
ys0=(P,q,La,R,K,I,J,t)
origin={v:0 for v in ys0};origin[V]=3*D
at=lambda r:cancel(r.subs(origin,simultaneous=True))
E=[low[6],H[19],low[10]-Z*low[9],low[3],H[23],H[18]]
M=Matrix([[at(r.diff(v)) for v in X] for r in E]);Mi=M.inv(method='DM')
cols={v:Mi*Matrix([at(r.diff(v)) for r in E]) for v in (P,q,La)}
core={'h17':H[17],'h15':H[15],'l5':low[5],'l11':low[11],'l9':low[9],'l7':low[7],
      'C15_9': H[15]-2*low[9]/B}
print('MF781_FULL_6ROW_PIVOT',factor(M.det().subs({A:0,F:0,G:0,Z:0,D:U/40})),flush=True)
for name,r in core.items():
 direct=at(r)
 grad=Matrix([[at(r.diff(v)) for v in X]])
 qjet=[factor(cancel(at(r.diff(v))-(grad*col)[0])) for v,col in cols.items()]
 print('MF781_LUNIT_H25_EXACT_BASE_FIRST',name,factor(direct),qjet,flush=True)
