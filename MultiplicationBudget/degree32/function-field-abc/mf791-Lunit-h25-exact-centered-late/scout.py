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
    H[n]=expand(sum(z))
low=env['Out']


from sympy import QQ
from sympy.polys.rings import ring
X=(R,K,I,J,V,t)
E=[low[6],H[19],low[10]-Z*low[9],low[3],H[23],H[18]]
gamma=(2*B-La)*(3*B-2*La)/(3*(4*B-La))
rows={'H17':H[17],'H15':H[15],'C5':low[5]-(B-La/3)*H[17],
      'C11':low[11]-H[17]/3,'C9':low[9]-gamma*H[15],
      'C79':low[7]-U*Z*low[9]/5}

o={v:0 for v in (*X,P,q,*late,La)};o[D]=U/40;o[V]=3*U/40;o[A]=(2*F*U-G)/(3*U)
at=lambda z:cancel(z.xreplace(o))
M=Matrix([[at(z.xreplace({j:x for j,x in o.items() if j != v}).diff(v)) for v in X] for z in E])
print('MF791_DET',factor(M.det()),flush=True)
mi=M.inv(method='DM')
variables=(ys[4],ys[6],ys[7],ys[9],Kap)
sens={}
for v in variables:
    ov={k:x for k,x in o.items() if k not in (v,)}
    sens[v]=mi*Matrix([at(z.xreplace(ov).diff(v)) for z in E])
print('MF791_SENS_RECOVERY_COMPLETE',flush=True)
for k,z in rows.items():
    gradient=Matrix([[at(z.xreplace({j:x for j,x in o.items() if j != v}).diff(v)) for v in X]])
    print('MF791_SENS',k,[(v,factor(at(z.xreplace({j:x for j,x in o.items() if j != v}).diff(v))-(gradient*sens[v])[0])) for v in variables],flush=True)
