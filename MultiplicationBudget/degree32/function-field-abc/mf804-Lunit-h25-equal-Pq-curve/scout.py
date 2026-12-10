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
F4,F7=ys[4],ys[7]
del late[F4],late[F7]
O=symbols("Soff")
ls=(P,q,La,F4,F7,O)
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
gamma=(2*B-La)*(3*B-2*La)/(3*(4*B-La))
rows={'H17':H[17],'H15':H[15],'C5':low[5]-(B-La/3)*H[17],
      'C11':low[11]-H[17]/3,'L9':low[9],
      'Cprime':low[7]+(2*A-F+2*D*Z-U*Z/4)*low[9]}
field=QQ.frac_field(B,U,F,G,Z,*ls)
rr,fr=ring('fr',field)
base={x:rr.zero for x in X};base[V]=rr(3*U/40)
base.update({F:fr*rr(F),G:fr*rr(G),Z:fr*rr(Z),**{v:fr*rr(v) for v in ls},A:fr*rr((2*F*U-G+O)/(3*U))})
vs=tuple(base)
o={i:0 for i in vs};o[D]=U/40;o[V]=3*U/40
M=Matrix([[cancel(z.xreplace({j:x for j,x in o.items() if j != i}).diff(i).xreplace(o)) for i in X] for z in E])
mi=[[field.from_sympy(x) for x in r] for r in M.inv(method='DM').tolist()]
def comp(z):
 return [(m,field.from_sympy(c)) for m,c in Poly(z.xreplace({D:U/40}),*vs).terms()]
erg=[comp(z) for z in E]; residues={k:comp(v) for k,v in rows.items()}
def cap(y):return rr.from_dict({(a,):c for (a,),c in y.items() if a<=4})
def ev(ls):
 z=rr.zero
 for m,c in ls:
  t=rr(c)
  for x,e in zip(vs,m):
   if e:t=cap(t*base[x]**e)
   if not t:break
  z+=t
 return z
print('MF804_SETUP',[len(r) for r in erg],flush=True)
for n in (1,2,3,4):
 vals=[ev(r).get((n,),field.zero) for r in erg]
 for x,line in zip(X,mi):base[x]-=fr**n*sum(c*v for c,v in zip(line,vals))
 print('MF804_SOLVED',n,flush=True)
for name,row in residues.items():
 out=ev(row)
 z3=field.to_sympy(out.get((3,),field.zero))
 z4=field.to_sympy(out.get((4,),field.zero))
 zero=dict.fromkeys(ls,0)
 poly=Poly(z4.xreplace(dict.fromkeys((La,F4,F7,O),0)),P,q)
 geo3=sum(co*P**i*q**j for (i,j),co in poly.terms() if i+j==3)
 print('MF804_GEOM3_ONE_FREEZE',name,factor(geo3),flush=True)
 for v in (P,q):
  print('MF804_LAMBDA_GEOM_S_ONE_FREEZE',name,v,factor(z4.diff(La).diff(v).diff(O).xreplace(zero)),flush=True)
  for w in (F4,F7):
   print('MF804_LATE_GEOM_ONE_FREEZE',name,v,w,factor(z3.diff(v).diff(w).xreplace(zero)),flush=True)
