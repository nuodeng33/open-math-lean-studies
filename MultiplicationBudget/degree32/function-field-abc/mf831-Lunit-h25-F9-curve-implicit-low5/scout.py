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
rows={"C5star":low[5]-(B-La/3)*H[17]+B*P*H[15],"H15":H[15],"H17":H[17],"C11":low[11]-H[17]/3}
p0,x0,f0,g0,z0,w4,w6,w7,w9,wk=symbols("P0 X0 f0 g0 z0 w4 w6 w7 w9 wk")
sb,qb,db=symbols("sb qb db")
basecoef=(B,U,p0,x0,f0,g0,z0,w4,w6,w7,w9,wk)
field=QQ.frac_field(*basecoef,sb,qb,db)
rr,fr=ring('fr',field)
base={x:rr.zero for x in X};base[V]=rr(3*U/40)
def power(power,coef):
 return fr**power*rr(field.from_sympy(coef))
base.update({
 P:power(10,p0),q:power(23,qb),La:power(14,x0**2),
 F:power(5,f0/x0),G:power(5,g0/x0),Z:power(5,z0/x0),
 A:power(5,(2*U*f0-g0)/(3*U*x0))+power(6,sb/(3*U)),
 delta:power(16,db),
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
def cap(y):return rr.from_dict({(a,):c for (a,),c in y.items() if a<=40})
def ev(ls):
 z=rr.zero
 for m,c in ls:
  t=rr(c)
  for x,e in zip(vs,m):
   if e:t=cap(t*base[x]**e)
   if not t:break
  z+=t
 return z
print('MF831_SETUP',[len(r) for r in erg],flush=True)
for n in range(1,41):
 vals=[ev(r).get((n,),field.zero) for r in erg]
 for x,line in zip(X,mi):base[x]-=fr**n*sum(c*v for c,v in zip(line,vals))
 if n%5==0 or n==38: print('MF831_SOLVED',n,flush=True)
f0ring=QQ.frac_field(*basecoef)
rr2,fr2=ring('fr2',f0ring)
sym=(sb,qb,db)
raw_rows={name:ev(expr) for name,expr in residues.items()}
starts={"H15":20,"H17":30,"C11":29,"C5star":0}
rows2={}
for name,poly in raw_rows.items():
    rows2[name]={}
    for (i,),c in poly.items():
       if i<starts[name] and c:
           raise ValueError(("unexpected leading layer",name,i,factor(field.to_sympy(c))))
       if i>=starts[name]:
           rows2[name][i-starts[name]]=Poly(field.to_sympy(c),*sym)
initial={sb:-3*U*p0**2/x0**2,qb:w9*x0/(2*U*p0**2),db:-U*p0**3/(3*x0**2)}
names=("H15","H17","C11")
for name in names:
 z=cancel(rows2[name][0].as_expr().subs(initial,simultaneous=True))
 if z!=0: raise ValueError((name,z))
jac=Matrix([[rows2[name][0].as_expr().diff(u).subs(initial,simultaneous=True) for u in sym] for name in names])
mi2=[[f0ring.from_sympy(cancel(z)) for z in row] for row in jac.inv(method='DM').tolist()]
vals={u:rr2(f0ring.from_sympy(c)) for u,c in initial.items()}
def ec(name,n):
    z=rr2.zero
    for i,poly in rows2[name].items():
       if i>n: continue
       for powers,c in poly.terms():
           zz=rr2(f0ring.from_sympy(c))*fr2**i
           for u,j in zip(sym,powers):
               if j: zz=rr2.from_dict({a:b for a,b in (zz*vals[u]**j).items() if a[0]<=n})
               if not zz: break
           z+=zz
    return z.get((n,),f0ring.zero)
for n in range(1,11):
 old=[ec(name,n) for name in names]
 for u,rrr in zip(sym,mi2):
    vals[u]-=fr2**n*sum(c*v for c,v in zip(rrr,old))
 print('MF831_TRUE_HSOLVE',n,flush=True)
for n in range(24,41):
 z=f0ring.to_sympy(ec("C5star",n))
 print('MF831_TRUE_F9_CURVE_C5STAR',n,factor(z),flush=True)
