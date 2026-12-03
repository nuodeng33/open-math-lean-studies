"""No geometric angle with n=0 loses both t pivots (exact arithmetic)."""
from flint import fmpq_mpoly_ctx as C,fmpq,fmpq_poly
r=C.get(('a','b','c','v','t'));a,b,c,v,t=r.gens();z=r.constant(0);o=r.constant(1)
def div(f,g):
 f=f[:];m=len(g)-1;q=[z]*(len(f)-m)
 for i in reversed(range(len(q))):
  q[i]=f[i+m]
  for j in range(m):f[i+j]-=q[i]*g[j]
 return q,f[:m]
D=[t,v,c,b,a,-o/2,o]
P,K=div([z]*16+[o],D);N=K[5];F=K[3]-K[4]
xs=list(r.gens())
def subs(g,j,V):
 xx=xs[:];xx[j]=V;return g.compose(*xx)
v0=-N.derivative(4).subs({3:0})/2
f=subs(F.derivative(4),3,v0)
nc=subs(N.subs({4:0}),3,v0);fc=subs(F.subs({4:0}),3,v0)
cden=f.derivative(2)
def reduce1(g):
 deg=g.degrees()[2];num=-f.subs({2:0})
 ret=r.constant(0)
 for mon,k in g.to_dict().items():
  e=mon[2];ret+=r.from_dict({mon[:2]+(0,)+mon[3:]:k})*num**e*cden**(deg-e)
 return ret
q0,rem=divmod(reduce1(nc),24*a-24*b+1)
assert not rem
q1=reduce1(fc)
res=q0.resultant(q1,1)
deg34=next(g for g,k in res.factor()[1] if g.degrees()[0]==34)
from flint import nmod_poly
from itertools import combinations
def prime(c,p):return int(c.numerator)*pow(int(c.denominator),-1,p)%p
def unib(g,index,p,known):
 D={}
 for k,val in g.to_dict().items():
  u=prime(val,p)
  for j,y in known.items():u*=pow(y,k[j],p)
  i=k[index];D[i]=(D.get(i,0)+u)%p
 return nmod_poly([D.get(i,0) for i in range(max(D,default=0)+1)],p)
def shape(deg0,p):
 P0=unib(deg0,0,p,{})
 if P0.degree()!=deg0.degrees()[0]:return []
 out=[]
 for rho,m in P0.roots():
  if m!=1:continue
  A=int(rho)
  g=unib(q0,1,p,{0:A});h=unib(q1,1,p,{0:A});B0=g.gcd(h)
  if g.degree()!=q0.degrees()[1] or B0.degree()!=1:continue
  B=int(B0.roots()[0][0]);den=prime(cden.subs({0:A,1:B}).leading_coefficient(),p)
  if not den:continue
  CC=-prime(f.subs({0:A,1:B,2:0}).leading_coefficient(),p)*pow(den,-1,p)%p
  V=prime(v0.subs({0:A,1:B,2:CC}).leading_coefficient(),p)
  out.append((A,B,CC,V))
 return out

from even_axis_native import build
def legal(head,p):
 A,B,CC,V=head
 ring,rows=build(None)
 t=nmod_poly([0,1],p);zero=t*0
 sc=t*0+1
 f=[g.subs({0:V,1:CC,2:B,3:A}) for g in rows]
 def poly(G):return unib(G,4,p,{})
 ids=(5,6,7,8)
 M=[[poly(g.derivative(i)) for i in ids]+[poly(g.subs(dict.fromkeys(ids,0)))] for g in f[1:6]]
 def det(m,red=None):
  if len(m)==1:return m[0][0]
  out=zero
  for j,g in enumerate(m[0]):
   v=g*det([z[:j]+z[j+1:] for z in m[1:]],red)
   out+=(-1)**j*(v if red is None else v%red)
  return out if red is None else out%red
 G=det(M)
 if not G or G.degree()!=5:return None
 def inv(a):
  g,b,c=a.xgcd(G)
  if g.degree()!=0:raise ValueError
  return b%G
 for use in combinations(range(5),4):
  mat=[M[i][:4] for i in use]
  try:de=inv(det(mat,G))
  except ValueError:continue
  z=[]
  for j in range(4):
   sub=[mat[k][:j]+[-M[i][4]]+mat[k][j+1:] for k,i in enumerate(use)]
   z.append(det(sub,G)*de%G)
  break
 else:return None
 def evalrow(f,coords):
  out=zero
  for k,c in f.to_dict().items():
   g=sc*prime(c,p)
   for i,j in enumerate(k):
    if j:g=g*pow(coords[i],j,G)%G
   out+=g
  return out%G
 base=[zero]*12;base[4]=t
 for j,val in zip(ids,z):base[j]=val
 def form(g,ix):
  const=evalrow(g,base)
  cs=[evalrow(g.derivative(i),base) for i in ix]
  return cs,const
 pairs=[form(g,(9,11)) for g in f[6:8]]
 DD=det([x for x,b in pairs],G)
 try:id0=inv(DD)
 except ValueError:return None
 for j,ix in enumerate([9,11]):
  yy=[rr[:j]+[-k]+rr[j+1:] for rr,k in pairs]
  base[ix]=det(yy,G)*id0%G
 P=[form(g,(10,)) for g in f[8:]]
 for i,((a,),b) in enumerate(P):
  try:ia=inv(a)
  except ValueError:continue
  base[10]=-ia*b%G
  common=G
  for g in f[8:]:common=common.gcd(evalrow(g,base))
  return common.degree(),i,use
 return None

def exceptional_cubic():
    P=fmpq_poly([5,-72,-2400,3840])/3840
    def co(g):
        D=g.to_dict()
        return [fmpq_poly([D.get((i,j,0,0,0),0) for i in range(g.degrees()[0]+1)])%P
                for j in range(g.degrees()[1]+1)]
    def remainder(f,g):
        dd,inv,_=g[-1].xgcd(P)
        assert dd==1
        while len(f)>=len(g):
            k=len(f)-len(g)
            m=f[-1]*inv%P
            f=[(val-(g[i-k]*m if k<=i else 0))%P for i,val in enumerate(f)]
            while f and not f[-1]:f.pop()
        return f
    h,g=co(q0),co(q1)
    while g:h,g=g,remainder(h,g)
    dd,inv,_=h[-1].xgcd(P)
    assert dd==1 and [(z*inv)%P for z in h]==[fmpq_poly([fmpq(-1,24),-1]),fmpq_poly([1])]
    den_zero=3840*a**3-2400*a**2-72*a+5
    assert subs(f,1,a+o/24)==-den_zero/192
    nc0=subs(nc,1,a+o/24)%den_zero
    fc0=subs(fc,1,a+o/24)%den_zero
    assert nc0.resultant(fc0,2).gcd(den_zero).is_constant()


def rational_shape():
    assert q0.subs({0:fmpq(1,8)}).gcd(q1.subs({0:fmpq(1,8)}))==b
    ring,allrows=build(None)
    ff=[g.subs({0:fmpq(1,128),1:fmpq(-1,64),2:0,3:fmpq(1,8)}) for g in allrows]
    tt=ring.gen(4)
    ids=(5,6,7,8)
    mat=[[g.derivative(i) for i in ids]+[g.subs(dict.fromkeys(ids,0))] for g in ff[1:6]]
    def det(m):
        if len(m)==1:return m[0][0]
        return sum(((-1)**i*z*det([r[:i]+r[i+1:] for r in m[1:]]) for i,z in enumerate(m[0])),ring.constant(0))
    assert det(mat)==-3*(1536*tt+1)*(512*tt+1)**4/2305843009213693952
    assert ff[1].subs({4:fmpq(-1,512)})==ring.constant(1)/2048
    vals={4:fmpq(-1,1536),5:fmpq(131,8),6:fmpq(21,32),7:fmpq(-53,512),8:fmpq(31,4096)}
    assert det([r[:4] for r in mat[:4]]).subs({4:vals[4]})!=0
    assert all(not g.subs(vals) for g in ff[1:6])
    sig=ff[6].subs(vals); ell=ff[7].subs(vals)
    zz=ring.gen(11)
    s1=ell.resultant(sig,11)
    s2=ff[9].subs(vals).resultant(sig,11)
    assert s1.gcd(s2).is_constant()


def main():
    assert F.degrees()[4]==N.degrees()[4]==1
    H=F.resultant(N,4)
    assert H.degrees()==(7,5,4,3,0)
    assert H.derivative(3).derivative(3).derivative(3)/6==-6*a+6*b-o/4
    assert N.derivative(4).derivative(3)==2
    assert cden==6*a-6*b+o/4
    cubic=3840*a**3-2400*a**2-72*a+5
    symbolic=(8*a-1)*(32*a**2-1)*deg34*cubic**3
    assert res/res.leading_coefficient()==symbolic/symbolic.leading_coefficient()
    red=unib(deg34,0,331,{})
    assert [(g.degree(),e) for g,e in red.factor()[1]]==[(34,1)]
    exceptional_cubic()
    rational_shape()
    for P,point in [(32*a*a-1,(30,5,22,6)),(deg34,(17,26,13,16))]:
        assert point in shape(P,31)
        assert legal(point,31)==(0,0,(0,1,2,3))
    print("Both t slopes zero: degree 1,2,34 shapes excluded; the cubic gives only the removed b pivot.")


if __name__=="__main__":
    main()
