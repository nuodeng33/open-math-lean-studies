"""The strict four-row point without any large-parameter assumption."""
if not __debug__: raise RuntimeError("no -O")
from pathlib import Path
p=Path(__file__).resolve().parent
from fractions import Fraction as F
import itertools
def run(k,cut=None):
 t=(p/k).read_text(encoding='utf8')
 if cut:t=t[:t.index(cut)]
 ns={'__file__':str(p/k),'__name__':'km'}
 exec(t,ns)
 return ns
check=run('68-four-active.py','if __name__')
b=F(6,29)
g0=check['g'](F(0),F(0))
gb=check['g'](F(0),b)
assert check['test']([check['g'](F(0),-b),g0])==(((0,0),(0,0),(0,0)),True)
R,J=check['weights']([gb,g0])
print('quarter ranks',len(R),len(set(R)),R[0],J[0])
assert len(check['C'])==166
assert check['test']([g0,g0])==(((0,0),(0,0),(0,0)),True)
support=[(i,j)for i in range(4)for j in range(4)if (i==0)!=(j==0)]
epsilon={(i,j):(+1 if (i,j)in [(0,1),(0,2),(1,0)]else -1)for i,j in support}
assert len(support)==6 and sum(epsilon.values())==0
assert sum((-1)**i*v for (i,j),v in epsilon.items())==0
assert sum((-1)**j*v for (i,j),v in epsilon.items())==0
assert check['test']([gb,g0])==(((0,0),(0,0),(0,0)),True)
line=run('67-line-indices.py','E=[mod')
def dual(M):
 return tuple(tuple(a if j<2 else -a for a in row)for j,row in enumerate(M))
L=[line['mod'](dual(Q))for Q in line['passive']()]
# in physical coordinates, Q=(B_1,B_2^dual) has second block negated
for b0 in [b,-b]:
 g=line['g'](F(0),b0)
 lX=list(map(line['mod'],line['D']))+L
 for X in lX:
    for Y in L:
        assert line['det4'](line['add'](line['move'](X,g),1,Y,line['i']))
print('PASS WIT all 2 x (148+36) x 36 and 3 x 166 strict cuts')
Z=run('66-aperture.py')
A=Z['rowsBase']()
C=Z['ax'](A,-1,Z['B0'])
J=Z['marked'](A)
T=Z['Db']
mk=Z['marked']
sumof=Z['sumof']
scale=Z['scale']
c=(1+2*b*b)/(1-2*b*b);s=2*b/(1-2*b*b)
# physical generator N corresponds to minus S3 in marked coordinates.
def boost(X,sign=1):
    # values are lists of rational and sqrt(2) components
    d=[{},{}]
    for h,coef in X.items():
       v={(0,0):coef}
       for i in range(16):
          if not (h>>i&1):continue
          q={}
          for (p,r),y in v.items():
             for j,z,t in [(i,c,0),(i^12,s*sign*(-1)**(i//4 in (1,2)),1)]:
                if r>>j&1:continue
                idx=(p^t,r+(1<<j))
                q[idx]=q.get(idx,0)+y*z*(1+p*t)*(-1)**((r>>j).bit_count())
          v=q
       for (p,k),y in v.items():d[p][k]=d[p].get(k,0)+y
    return [Z['clean'](u)for u in d]
def sign(a,b):
 return (-1)**sum((b&((1<<j)-1)).bit_count()for j in range(16)if a>>j&1)
def integrate(a,b):
 return sum(v*b.get(65535^k,0)*sign(k,65535^k)for k,v in a.items())
def m0(g):
 return sum(v*A.get(65535^k,0)*sign(k,65535^k) for k,v in g.items())
def cf(h,j):return int((h^1)==j)*(-1)**((h%4).bit_count())
def mxy(U):
 ans={}
 for j in range(16):
    for i in range(16):
       k=j^1
       a=cf(i,j)*m0(U)
       for mask,v in U.items():
           if not (mask>>i&1):continue
           h=mask^(1<<i)
           if h>>k&1:continue
           r=h|(1<<k)
           q=A.get(65535^r,0)
           if not q:continue
           sg=(-1)**((mask&((1<<i)-1)).bit_count()+(h&((1<<k)-1)).bit_count())
           a-=2*v*q*sg*sign(r,65535^r)*cf(k,j)
       if a:ans[i,j]=a
 return ans
def mxx(U):
 out=[{},{}];Q=Z['mul']
 for i,j in itertools.combinations(range(16),2):
    x={(1<<i)|(1<<j):1}
    xx=2*integrate(Z['lower'](x,U),A)
    yy=-2*integrate(U,Q(A,Q({1<<(i^1):cf(i^1,i)},{1<<(j^1):cf(j^1,j)})))
    if xx:out[0][i,j]=xx
    if yy:out[1][i,j]=yy
 return out
def q9():
 return {(i,j):(-1)**(i//4 in (1,2))*cf(i^12,j)for i in range(16)for j in range(16)if cf(i^12,j)}
def q1():return {(i,i+1):1 for i in range(0,16,2)}
aa,aa1=boost(A)
cc,cc1=boost(C)
tt,tt1=boost(J)
print("coeffs before ratios",m0(aa),m0(cc),m0(aa1),m0(cc1))
assert m0(aa1)==m0(cc1)==0
assert not mxy(aa) and not mxy(cc)
def fl(d):
 assert d
 v=d[next(iter(d))]*q9()[next(iter(d))]
 assert d==scale(v,q9())
 return v
ax,cy=fl(mxy(aa1)),fl(mxy(cc1))
rr,ss=mxx(tt1)
qn={(i,j):(-1)**(i//4 in [1,2])for i in range(16)for j in range(i+1,16)if (i^13)==j and i%2==0}
qn.update({(i,j):-(-1)**(i//4 in [1,2]) for i in range(16)for j in range(i+1,16)if (i^13)==j and i%2})
assert rr==scale(rr[0,13],qn)
assert ss==scale(-1,rr)
xx,yy=mxx(tt)
assert xx==yy==scale(xx[0,1],q1())
w=m0(aa);z=m0(cc)
z0=z/w
point=(cy-z0*ax)/w
mix=xx[0,1]/(3*w)
print('raw Q9 sqrt2',ax,cy,'C_3/rt2',point,'old P/rt2',mix,'tau',3-z0)
print('N',float(point/mix),float(3-z0))
b0=rr[0,13]/(3*w)
print('b0',b0,'ratio',float(b0/mix))

d2=F(5,2);cost=d2+2-z0
def K(f):
 r=1+2*f*f
 return mix*r+4*f*b0,b0*r+2*f*mix,point*(1-2*f*f)
aL,bL,eL=K(F(-13,80));aR,bR,eR=K(F(-4,25))
assert bL<0<bR
a=bR*aL-bL*aR
e=bR*eL-bL*eR
gain=10*(e/a/cost)**2
target=F(149,500)
print('square of final gain',gain)
print('check',float(gain)**.5,float(target))
assert gain>target**2
assert all(v>0 for v in (w,a,e,cost))
assert (w,z,ax,cy,mix,b0)==(
 F(19473150699839229184315456,122295567986652652247041),
 F(-15384709781341210759426560,122295567986652652247041),
 F(-6033236920907230695289728,122295567986652652247041),
 F(8719628323602544858498032,122295567986652652247041),
 F(1100913250956421916008047,2434143837479903648039432),
 F(84843304649267038820253,608535959369975912009858))
print('PASS exact coefficients, positivity and rational lower bound')
