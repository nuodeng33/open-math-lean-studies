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
ls=(P,La); late[q]=0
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
gamma=B/2-11*La/24
rows={'H17':H[17],'H15':H[15],'C5':low[5]-(B-La/3)*H[17],
      'C11':low[11]-H[17]/3,'L9':low[9],
      'C79':low[7]-U*Z*low[9]/5, 'C9':low[9]-gamma*H[15],
      'Cprime':low[7]+(2*A-F+2*D*Z-U*Z/4)*low[9]}
field=QQ.frac_field(B,U,*ls)
rr,fr=ring('fr',field)
base={x:rr.zero for x in X};base[V]=rr(3*U/40)
base.update({v:fr*rr(v) for v in ls})
center={D:U/40,F:0,G:0,Z:0,A:0}
E=[e.xreplace(center) for e in E];rows={k:e.xreplace(center) for k,e in rows.items()}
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
print('MF822_SETUP',[len(r) for r in erg],flush=True)
for n in (1,2,3,4):
 vals=[ev(r).get((n,),field.zero) for r in erg]
 for x,line in zip(X,mi):base[x]-=fr**n*sum(c*v for c,v in zip(line,vals))
 print('MF822_SOLVED',n,flush=True)
for name,row in residues.items():
 out=ev(row)
 for n,ip,il in ((4,4,0),(4,3,1),(4,2,2),(4,1,3),(4,0,4)):
  z=Poly(field.to_sympy(out.get((n,),field.zero)),P,La).coeff_monomial(P**ip*La**il)
  if n==4: z=z.subs(A,0)
  print('MF822_GEOMETRY_WEIGHT_AXIS',name,ip,il,factor(z),flush=True)
