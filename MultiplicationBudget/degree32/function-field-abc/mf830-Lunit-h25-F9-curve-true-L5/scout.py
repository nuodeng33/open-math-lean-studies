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
late={v:0 for n,v in ys.items() if n not in (2,3,4,5,6,7,9)}
H={}
for n,r in raw.items():
    base=3 if n in (17,18,15) else 1
    z=[]
    for (a,b),c in Poly(r,W,S).terms():
        assert base-a-3*b>=0,(n,a,b)
        z.append(c*q**(base-a-3*b)*t**b)
    H[n]=expand(sum(z).subs(late,simultaneous=True))
low={n:p.subs(late,simultaneous=True) for n,p in env['Out'].items()}


from sympy import QQ
from sympy.polys.rings import ring
X=(R,K,I,J,V,t)
E=[low[6],H[19],low[10]-Z*low[9],low[3],H[23],H[18]]
delta=symbols("delta")
rows={"C5star":low[5]-(B-La/3)*H[17]+B*P*H[15]}
p0,x0,f0,g0,z0,w4,w6,w7,w9,wk=symbols("P0 X0 f0 g0 z0 w4 w6 w7 w9 wk")
field=QQ.frac_field(B,U,p0,x0,f0,g0,z0,w4,w6,w7,w9,wk)
rr,fr=ring('fr',field)
base={x:rr.zero for x in X};base[V]=rr(3*U/40)
def power(power,coef):
 return fr**power*rr(field.from_sympy(coef))
base.update({
 P:power(10,p0),q:power(23,w9*x0/(2*U*p0**2)),La:power(14,x0**2),
 F:power(5,f0/x0),G:power(5,g0/x0),Z:power(5,z0/x0),
 A:power(5,(2*U*f0-g0)/(3*U*x0))+power(6,-p0**2/x0**2),
 delta:power(16,-U*p0**3/(3*x0**2)),
 ys[4]:power(24,w4),ys[7]:power(24,w7),ys[6]:power(29,w6/x0),
 ys[9]:power(29,w9/x0),Kap:power(29,wk/x0),
})
center={D:U/40+delta}
E=[e.xreplace(center) for e in E];rows={k:e.xreplace(center) for k,e in rows.items()}
vs=tuple(base)
o={i:0 for i in vs};o[D]=U/40;o[V]=3*U/40
M=Matrix([[cancel(z.xreplace({j:x for j,x in o.items() if j != i}).diff(i).xreplace(o)) for i in X] for z in E])
mi=[[field.from_sympy(x) for x in r] for r in M.inv(method='DM').tolist()]
def comp(z):
 return [(m,field.from_sympy(c)) for m,c in Poly(z.xreplace({D:U/40}),*vs).terms()]
erg=[comp(z) for z in E]; residues={k:comp(v) for k,v in rows.items()}
def cap(y):return rr.from_dict({(a,):c for (a,),c in y.items() if a<=38})
def ev(ls):
 z=rr.zero
 for m,c in ls:
  t=rr(c)
  for x,e in zip(vs,m):
   if e:t=cap(t*base[x]**e)
   if not t:break
  z+=t
 return z
print('MF830_SETUP',[len(r) for r in erg],flush=True)
for n in range(1,39):
 vals=[ev(r).get((n,),field.zero) for r in erg]
 for x,line in zip(X,mi):base[x]-=fr**n*sum(c*v for c,v in zip(line,vals))
 if n%5==0 or n==38: print('MF830_SOLVED',n,flush=True)
for name,row in residues.items():
 out=ev(row)
 for n in range(24,39):
  z=field.to_sympy(out.get((n,),field.zero))
  print('MF830_F9_CURVE_L5',name,n,factor(z/x0**2),flush=True)
