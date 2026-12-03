"""Exclude b+1 a 2-adic unit on the full integral physical chart with n=0.

All normal Taylor coefficients are extracted over the integers before taking
residues. Six unit pivots leave four residue coordinates modulo one monic quadratic.
"""
from even_axis_binary_lift import true_rows
from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx
O,fs=true_rows();val,c,b,a,t,e,l,g,s,k=O.gens();orig=O.gens();one=O.constant(1);zero=O.constant(0)
D=[t,val,c,b,a,-one,one];K=[zero]*16+[one]
for j in reversed(range(11)):
 for i in range(6):K[j+i]-=K[j+6]*D[i]
fs.append(K[5])
R=fmpz_mpoly_ctx.get(('C','a','b','d','s'));C,A,B,d,S=R.gens();u=R.constant(1)
F=nmod_mpoly_ctx.get(R.names(),2)
vv=(B+1)*d+A+B+C;tt=A*d**2+A*d+B*d+C*d+d**3+d**2
kk=B+A**2+S**2+1+(S+1)*d
base=[vv,C,B,A,tt,u,R.constant(0),R.constant(0),S,kk]
rel=A**4+A**2+A*(B+1)+B**2+B+1+C*C+(B+1)*C+(B+1)**2*d+(B+1)*d**2
def vmap(f):return f.compose(*base,ctx=R)%rel
def red(f):return F.from_dict({k:int(c)%2 for k,c in f.to_dict().items()})
P=red(rel);C,A,B,d,S=F.gens();U=B+1
# Inclusion of every actual residue on the displayed centre.
def check_initial():
    mod=nmod_mpoly_ctx.get(("v","c","b","a","t","e","l","g","s","k","d"),2)
    v,c,b,a,t,e,l,g,s,k,d=mod.gens();one=mod.constant(1);zero=mod.constant(0)
    low=[mod.from_dict({m+(0,):int(u)%2 for m,u in row.to_dict().items()}) for row in fs]
    assert low[2]==(b+1)**2*(b*(1+e)+l) and low[7]==(b+1)*(1+e+l)
    p=(a**4+a*a+a*(b+1)+b*b+b+1+c*c+(b+1)*c+(b+1)**2*d+(b+1)*d*d)
    tt=a*d*d+a*d+b*d+c*d+d**3+d*d
    zz=list(mod.gens());zz[0]=(b+1)*d+a+b+c
    assert low[10].compose(*zz)==(b+1)*p
    assert low[0].compose(*zz)+(a+d)*low[10].compose(*zz)==(b+1)**2*(t+tt)
    zz[4]=tt;zz[5]=one;zz[6]=zero
    # The mod-2 c-relation is monic after placing c first.
    target=nmod_mpoly_ctx.get(("c","a","b","d","s","g","k"),2)
    def transfer(h):
        return target.from_dict({(m[1],m[3],m[2],m[10],m[8],m[7],m[9]):u for m,u in h.to_dict().items()})
    assert (transfer(low[3].compose(*zz)+(b+1)**2*g)%transfer(p)).is_zero()
    assert (transfer(low[1].compose(*zz)+(b+1)*(k+b+a*a+s*s+1+(s+1)*d))%transfer(p)).is_zero()
check_initial()
data=[]
for f in fs:
 b0=vmap(f);assert all(int(c)%2==0 for c in b0.to_dict().values())
 js=[vmap(f.derivative(1)+f.derivative(0))]+[vmap(f.derivative(i)) for i in (4,5,6,7,9)]
 data.append([red(x) for x in js]+[red(b0//2)])

def det(mat):
 if len(mat)==1:return mat[0][0]
 return sum((h*det([r[:i]+r[i+1:] for r in mat[1:]])%P for i,h in enumerate(mat[0]) if h),F.constant(0))%P
use=[10,0,2,7,3,1];jj=[[row[i] for i in range(6)] for row in [data[k] for k in use]]

rr=[]
assert det(jj)==U**11
for i in [4,5,6,8,9]:
 val=det([data[k] for k in use+[i]])
 while val and not val%U:val//=U
 rr.append(val)
 assert not val
ds=[]
for j in range(6):
 v=det([rw[:j]+[rw[-1]]+rw[j+1:6] for rw in [data[i] for i in use]])
 power=11
 while power and not v%U:v//=U;power-=1
 ds.append((v,power))
# lift the six solved corrections to the same denominator
WI=R.gen(2)+1
Wden=WI**2
def lift(p):
 return R.from_dict({k:int(v) for k,v in p.to_dict().items()})
corr=[lift(val*U**(2-de)) for val,de in ds]
def derivative(f,j):
 if j==0:return f.derivative(1)+f.derivative(0)
 return f.derivative([None,4,5,6,7,9][j])
aug=[]
for f,lin in zip(fs,data):
 N=vmap(f)*Wden**2
 for j,y in enumerate(corr):
  g=derivative(f,j)
  N+=2*Wden*vmap(g)*y
  for i,z in enumerate(corr[:j+1]):
   h=derivative(g,i)
   if i==j:h=h//2
   N+=4*vmap(h)*y*z
 N=N%rel
 assert all(int(z)%4==0 for z in N.to_dict().values())
 aug.append(lin[:6]+[red(N//4)])
rr=[]
for i in [4,5,6,8,9]:
 val=det([aug[k] for k in use+[i]])
 while val and not val%U:val//=U
 rr.append(val)
assert rr[0]==(S+1)**2*(A**2+B+d**2+1)**2
assert rr[3]==(S+1)*((S+1)*(A**2+d**2)+B**2+B*S+B+S)**2
second=[]
for j in range(6):
 v=det([rw[:j]+[rw[-1]]+rw[j+1:6] for rw in [aug[i] for i in use]])
 v=v.subs({4:1})
 power=15
 while power and not v%U:v//=U;power-=1
 second.append((v,power))
from itertools import combinations_with_replacement
from collections import Counter
from math import factorial,prod
ZI=R.gens();co,aa,bi,di,si=ZI
D0=(bi+1)**4
Smap=list(ZI);Smap[4]=1+2*si
def subS(g):return g.compose(*Smap)
def mod16(g,n=16):
 return R.from_dict({k:int(c)%n for k,c in (g%rel).to_dict().items() if int(c)%n})
disp=[mod16(2*subS(g)*(bi+1)**2+4*lift(h)*(bi+1)**(4-p2))
      for g,(h,p2) in zip(corr,second)]
def coeffterm(f,J):
 g=f
 for j in J:g=derivative(g,j)
 m=prod(factorial(v) for v in Counter(J).values())
 return subS(vmap(g//m))
third_rows=[]
for ix,f in enumerate(fs):
 total=mod16(subS(vmap(f))*D0**3)
 for d0 in range(1,4):
  for J in combinations_with_replacement(range(6),d0):
   val=mod16(coeffterm(f,J)*D0**(3-d0))
   for j in J:val=mod16(val*disp[j])
   total=mod16(total+val)
 assert all(int(c)%8==0 for c in total.to_dict().values()),ix
 third_rows.append([p.subs({4:1}) for p in data[ix][:6]]+[red(total//8)])
r3=[]
for i in [4,5,6,8,9]:
 val=det([third_rows[k] for k in use+[i]])
 while val and not val%U:val//=U
 r3.append(val)

dS=list(F.gens());dS[4]=A*A+B
rs=[f.compose(*dS) for f in r3];q=rs[4]
assert r3[3]+r3[4]==(B+1)**2*(S+A**2+B)
assert q.subs({1:1})==(B+1)**3

# Eliminate the marked root c and the Artin-Schreier coordinate d.
planes=[]
for row in rs[:3]:
    plane=P.resultant(row,0).resultant(q,3)
    while plane and not plane%U:plane//=U
    plane,rem=divmod(plane,(A+1)**8)
    assert not rem
    planes.append(plane)
for slot,var in [(1,B),(2,A)]:
    projected=[planes[i].resultant(planes[j],slot) for i,j in ((0,1),(0,2),(1,2))]
    common=projected[0].gcd(projected[1]).gcd(projected[2])
    assert common==(var**9+var+1)**4*(var+1)**480

field=fq_default_ctx(2,36,"x")
polys=fq_default_poly_ctx(field)
m=polys([field(i) for i in (1,1,0,0,0,0,0,0,0,1)])
roots=m.roots()
assert len(roots)==9
root=roots[0][0]
assert len(set(str(root**(2**j)) for j in range(9)))==9
def in_field(f,j,point):
    values=[field.zero() for _ in range(f.degrees()[j]+1)]
    for mon,co in f.to_dict().items():
        value=field.one()
        for i,ex in enumerate(mon):
            if i!=j and ex:value*=point[i]**int(ex)
        values[mon[j]]+=value
    return polys(values)
count=0
for j in range(9):
    point=[field.zero(),root,root**(2**j),field.zero(),field.zero()]
    dp=in_field(q,3,point)
    assert dp.degree()==2
    for dd,e1 in dp.roots():
        point[3]=dd
        cp=in_field(P,0,point)
        assert cp.degree()==2
        for cc,e2 in cp.roots():
            point[0]=cc
            count+=1
            assert any(not in_field(f,0,point)(cc).is_zero() for f in rs)
assert count==36
print("All b+1-unit points on the integral dyadic physical chart are excluded; tested",count,
      "closed-coordinate combinations in F_(2^36) for one a representative.")
