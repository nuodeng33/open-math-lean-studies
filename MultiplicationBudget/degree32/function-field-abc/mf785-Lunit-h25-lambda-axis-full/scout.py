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
E=[low[6],H[19],low[10]-Z*low[9],low[3],H[23],H[18]]
orig={x:0 for x in (*X,P,q,A,F,G)}
orig[D]=U/40
orig[V]=3*U/40
at=lambda z:cancel(z.subs(orig,simultaneous=True))
rem={'H17':H[17],'H15':H[15],'L5':low[5],'L7':low[7],'L9':low[9],'L11':low[11]}
print('MF784_UNFORCED_LAMBDA_ROWS',[factor(at(r)) for r in E],flush=True)
print('MF784_UNFORCED_LAMBDA_REMAINDERS',{k:factor(at(v)) for k,v in rem.items()},flush=True)
M=Matrix([[at(r.diff(v)) for v in X] for r in E])
Mi=M.inv(method='DM')
for name,r in rem.items():
 row=Matrix([[at(r.diff(v)) for v in X]])*Mi
 for w in (A,F,G,Z,D,P,q):
  der=cancel(at(r.diff(w))-(row*Matrix([at(e.diff(w)) for e in E]))[0])
  if der!=0:print('MF784_EXACT_AXIS_SENSITIVITY',name,w,factor(der),flush=True)
print('MF784_EXACT_UNFORCED_AXIS_ALL_SENSITIVITIES',flush=True)
