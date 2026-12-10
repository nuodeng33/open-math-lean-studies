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
      'Cprime':low[7]+(2*A-F+2*D*Z-U*Z/4)*low[9]}

o={v:0 for v in (*X,P,q,*late,La)}
o[V]=3*U/40
o[D]=U/40
o[A]=(2*F*U-G)/(3*U)
def at(z):
    return cancel(z.xreplace(o))
def der(z,*var):
    return at(z.xreplace({k:x for k,x in o.items() if k not in var}).diff(*var))
assert all(at(z)==0 for z in E)
Mat=Matrix([[der(z,x) for x in X] for z in E])
inv=Mat.inv(method='DM')
vdir={v:-inv*Matrix([der(z,v) for z in E]) for v in (P,q,ys[4],ys[6],ys[7],ys[9],Kap)}
print('MF835_JACOBIAN',factor(Mat.det()),flush=True)
C5=rows['C5']
grad=Matrix([[der(C5,x) for x in X]])
row=grad*inv
pull=[C5,*E]
def mixed(z,v,w):
    av,aw=vdir[v],vdir[w]
    return der(z,v,w)+sum(der(z,v,x)*u+der(z,w,x)*t for x,t,u in zip(X,av,aw))+sum(der(z,x,y)*t*u for x,t in zip(X,av) if t!=0 for y,u in zip(X,aw) if u!=0)
for w in (ys[4],ys[6],ys[7],ys[9],Kap):
    for v in (P,q):
        val=[mixed(z,v,w) for z in pull]
        print('MF835_EXACT_C5_CENTERED_LATE_GEOMETRY',w,v,factor(val[0]-(row*Matrix(val[1:]))[0]),flush=True)
