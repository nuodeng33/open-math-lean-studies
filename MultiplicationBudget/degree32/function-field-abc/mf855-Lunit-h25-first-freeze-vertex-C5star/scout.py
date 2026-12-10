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
from sympy import series
gamma=series((2*B-La)*(3*B-2*La)/(3*(4*B-La)),La,0,3).removeO()
c9=low[9]-gamma*H[15]+B*A*H[17]/2-3*B*A*P*H[15]/2
cp=low[7]+(2*A-F+2*D*Z-U*Z/4)*low[9]
rows={"C5star":low[5]-(B-La/3)*H[17]+B*P*H[15],"C9star":c9,"C9sharp":c9-B*P*(U*Z-5*F)*H[15]/10,"Cprime":cp,"L7":low[7],"H15":H[15],"H17":H[17],"C11":low[11]-H[17]/3}
p0,l0,s0,q0,f0,g0,z0,w4,w6,w7,wk,w9,d0=symbols("P0 L0 S0 q0 f0 g0 z0 w4 w6 w7 wk w9 delta0")
field=QQ.frac_field(B,U,p0,l0,s0,q0,f0,g0,z0,w4,w6,w7,wk,w9,d0)
rr,fr=ring('fr',field)
base={x:rr.zero for x in X};base[V]=rr(3*U/40)
def power(power,coef):
 return fr**power*rr(field.from_sympy(coef))
base.update({
 P:power(2,p0),q:power(4,q0),La:power(4,l0),
 F:rr(f0),G:rr(g0),Z:rr(z0),
 A:rr((s0+2*U*f0-g0)/(3*U)),
 delta:power(2,d0),
 ys[4]:power(4,w4),ys[7]:power(4,w7),ys[6]:power(4,w6),
 ys[9]:power(4,w9),Kap:power(4,wk),
})
center={D:U/40+delta}
E=[e.xreplace(center) for e in E];rows={k:e.xreplace(center) for k,e in rows.items()}
vs=tuple(base)
o={i:0 for i in vs};o[D]=U/40;o[V]=3*U/40;o[A]=(s0+2*U*f0-g0)/(3*U);o[F]=f0;o[G]=g0;o[Z]=z0
assert all(cancel(z.xreplace(o))==0 for z in E)
M=Matrix([[cancel(z.xreplace({j:x for j,x in o.items() if j != i}).diff(i).xreplace(o)) for i in X] for z in E])
mi=[[field.from_sympy(x) for x in r] for r in M.inv(method='DM').tolist()]
def comp(z):
 return [(m,field.from_sympy(c)) for m,c in Poly(z.xreplace({D:U/40}),*vs).terms()]
erg=[comp(z) for z in E]; residues={k:comp(v) for k,v in rows.items()}
def cap(y):return rr.from_dict({(a,):c for (a,),c in y.items() if a<=8})
def ev(ls):
 z=rr.zero
 for m,c in ls:
  t=rr(c)
  for x,e in zip(vs,m):
   if e:t=cap(t*base[x]**e)
   if not t:break
  z+=t
 return z
print('MF855_SETUP',[len(r) for r in erg],flush=True)
for n in range(1,9):
 vals=[ev(r).get((n,),field.zero) for r in erg]
 for x,line in zip(X,mi):base[x]-=fr**n*sum(c*v for c,v in zip(line,vals))
 print('MF855_SOLVED',n,flush=True)
for name,row in residues.items():
 out=ev(row)
 for n in range(1,9):
  z=field.to_sympy(out.get((n,),field.zero))
  print('MF855_FIRST_FREEZE_E2_VERTEX_WEIGHTED',name,n,factor(z),flush=True)
