"""MF-25 J11: uniform A-index on the entire positive R15 half-fiber.
Python 3.11+ and python-flint 0.9.0; --cross also needs SymPy and upstream sources.
"""
import sys,hashlib,runpy
from pathlib import Path
if not __debug__:raise RuntimeError('enable assertions')
src=(Path(sys.argv[sys.argv.index('--j10')+1]) if '--j10' in sys.argv else
     Path(__file__).resolve().parent.parent/'J10'/'verify-j10-escape.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='4c364e24b9c7d275ef50ec8db264565cd88ffc0ad9418090fc509bda4530f00b'
a10=runpy.run_path(str(src));a9=a10['a9']
P,Q,p,H,B,ta,index,positive=[a9[v] for v in 'P Q p H B ta index positive'.split()]
sturm,pos=a10['sturm'],a10['pos']
S=a9['S'].copy();S[3]=Q(1,2)
M1=a9['M1']-p**3/2
L=M1.derivative()*B-M1*B.derivative()
U=L.derivative()*B-2*L*B.derivative()
h51=P([276682675261581268725, 470133818643013015260, 60605422406373952439412, 118460876079924588517704, -2073422162419629653708352, 5209766418661498056668416, 10550538171731664877374720, -109025968917749345391011328, 203752987582899043456172928, 226103396439887950766559744, 444847380501390558854164992, 18412792642227832774661753856, -16182548210533372069747885056, -41458423781595679915830128640, 20545935115230678433955770368, -15829757333138787425005289472, 6970733187851338064821665792, 128312893994629241986815393792, -44330983286887196105934569472, 61196864645775694465028063232, -454624007289479107345795645440, -4047901909874209411583066505216, 3614446493918895153308406644736, 5853542476670145157617929945088, -3491326342488757525251168927744, 2124461253885860951402144071680, -72573182572779435272089632768, 703982625181112879966519820288, 243656558863518073950302109696, -570275401762484425907905757184, -1537625908976499007727440232448, -5189082581008997308844935741440, 5148515761469413025115977809920, 8808581417758917059921961811968, -2643182515442326994973175578624, 379803498998589581848970526720, 29123834786395178254706147328, -10687080418178341838253981696, -86776448351824268712732524544, 89080415602911093188494098432, 102507977757369221506890989568, 43018498881330584876495142912, -170919152915427342947375382528, -298764088091371822175402065920, 24429404362945428427993251840])
assert ta(a9['g51'])==7 and index(a9['g51'],h51)==-7
pos(50*H*B**3-2*p**3*U,21)
A=p*M1
q1=A.derivative()*B-A*B.derivative()
q2=q1.derivative()*B-2*q1*B.derivative()
q3=q2.derivative()*B-3*q2*B.derivative()
assert [q.degree() for q in (q1,q2,q3)]==[14,19,24]
pos(-p*q2+q1*B-3*B**3,20)
pos(q1+(32-Q(7,2)*p)*B**2,14)
assert sturm(q3,Q(1,5),2)==1
pos(-2*q2-Q(4,3)*B**3,19,0,Q(1,5))
pos(-2*q2-Q(4,3)*B**3,19,2)
pos(2*q2-7*B**3,19,0,6)
pos(q3,24,6)
pos(2*p**3*U+32*H*B**3,21,0,6)
assert q3[0]>0 and positive(q3)==4
D0=a9['D']
assert D0(Q(145087,100000))>0>D0(Q(145088,100000))
assert ta(a9['mz'](Q(3,2)))==2 and ta(a9['mz'](Q(112,25)))==2
for sig,l,r,z0 in [(-1,194,195,-102),(1,106,107,273)]:
    h=200*p**6+360*sig*p**5-800
    assert h(Q(l,100))<0<h(Q(r,100))
    pos(100*p**6+360*sig*p**5+(48-256*Q(z0,100))*p**4+200,6)
assert Q(48,65)*(-21)>-16 and Q(7*65536,64*715)>6
assert Q(7,16)*64+16==44 and Q(44,8)<6
assert -36+8*Q(12,5)<-16
print('J11: S3=1/2. L51, external strips, D0, F radial thresholds rechecked.')
from math import comb,gcd
from functools import lru_cache
from fractions import Fraction as Fr
from collections import Counter
D=1<<27
zero=(0,)*6
def c(v=0,x=0,y=0,z=0,q=0,r=0):return (v,x,y,z,q,r)
def scale(v,s):return tuple(s*u for u in v)
def plus(*v):return tuple(map(sum,zip(*v)))
def negpoly(g,sign):return [scale(v,sign**i) for i,v in enumerate(g)]
def polynomials(delta=-3072):
 # Positive multiple G=(-B)*Psi in units 1/6144. delta is 6144*(S3-1).
 b=[384,0,0,1344,768,-384,96]
 m=[-32,-96,-1476,4204+delta,984,-68,-32,9,-3]
 G=[zero]*10
 for i,a in enumerate(b):
  G[i]=plus(G[i],c(y=a//4))
  G[i+1]=plus(G[i+1],c(x=a))
  G[i+2]=plus(G[i+2],c(z=-a//4))
 for i,a in enumerate(m):G[i+1]=plus(G[i+1],c(-a))
 # m*8, n*24
 m=[c(5000),c(12000),c(11100,z=-4800,r=-11520),
  c(58150,z=-42240,q=12960,r=-11520),
  c(73524,z=-36108,q=9072,r=-3456),c(31305,z=-7896),c(5027,z=-1128)]
 n=[c(y=3000),c(800,x=7200,y=1800,q=-1440),c(3040,x=5760,z=-1620,q=-720),
  c(3243,x=1152,y=-96,z=-1944,q=288),c(611),c(94)]
 F=[c(-100),zero,c(y=-128),zero,c(24,z=-128),c(120),c(25)]
 # root test u^3*(C5+T), two forms, times 3
 t=[c(-1140),zero,c(y=-2304),c(-296,x=-1536),c(120),c(600),c(165)]
 s=[c(660),zero,zero,c(-296,x=-1536),c(-312,z=2304),c(-1560),c(-285)]
 return G,m,n,F,t,s
G,m,n,F,t,s=polynomials()
def norm(v):
 g=gcd(*v)
 return tuple(x//g for x in v) if g else zero
def hom(poly,a,b):
 # Coefficients of sum P_i (a_num+b_num*w)^i (a_den+b_den*w)^(n-i)
 n=len(poly)-1
 A,N=a
 B,M=b
 out=[]
 for j in range(n+1):
  terms=[]
  for i,row in enumerate(poly):
   coef=sum(comb(i,k)*A**(i-k)*B**k*comb(n-i,j-k)*N**(n-i-(j-k))*M**(j-k)
       for k in range(max(0,j+i-n),min(i,j)+1))
   if coef:terms.append(scale(row,coef))
  out.append(norm(plus(*terms)) if terms else zero)
 return tuple(out)
def pt(a):
 if a is None:return (1,0)
 q=Fr(a);return q.numerator,q.denominator
def nodes(tup):return [pt(a) for a in tup]
@lru_cache(None)
def specs(poly,us):
 poly=list(poly)
 return [hom(poly,a,b) for a,b in zip(us,us[1:])]
def cert(poly,us):
 assert all(a*d<c*b for (a,b),(c,d) in zip(us,us[1:]))
 return specs(tuple(poly),tuple(us))
def signs(box):
 xl,xh,yl,yh,zl,zh=box
 def sg(vec):
  a,b,c,d,e,f=vec
  lo=a*D+b*(xl if b>=0 else xh)+c*(yl if c>=0 else yh)
  hi=a*D+b*(xh if b>=0 else xl)+c*(yh if c>=0 else yl)
  if not (e or f):
   lo+=d*(zl if d>=0 else zh)
   hi+=d*(zh if d>=0 else zl)
   return (lo>0)-(hi<0)
  q0=3*zl*(d*D**2+zl*(e*D+f*zl))
  q1=q0+(zh-zl)*(d*D**2+zl*(2*e*D+3*f*zl))
  q3=3*zh*(d*D**2+zh*(e*D+f*zh))
  q2=q3-(zh-zl)*(d*D**2+zh*(2*e*D+3*f*zh))
  return (lo*3*D**2+min(q0,q1,q2,q3)>0)-(hi*3*D**2+max(q0,q1,q2,q3)<0)
 return sg

from itertools import product
Sg=(-1,1)
states=[(g,a,b,k) for g,a,b,k in product(Sg,repeat=4) if g!=b or a==g]
bad=-50
def arcs(s):
 g,a,b,k=s
 if a==b==-g:yield ((-g,a,b,k),1)
 if a==-k:yield ((g,-a,b,k),0)
 if b==-k:yield ((g,a,-b,k),0)
def travel(turn=0,da=0,db=0):
 n=len(states)
 T=[[bad]*n for _ in range(n)]
 for i,s0 in enumerate(states):
  T[i][i]=0
  g,a,b,k=s0
  if k==-turn and (not da or da==a) and (not db or db==b):T[i][states.index((g,a,b,-k))]=0
  for t,w in arcs(s0):
   if t in states:T[i][states.index(t)]=w
 for j in range(n):
  for i in range(n):
   for h in range(n):
    if T[i][j]>=0 and T[j][h]>=0:T[i][h]=max(T[i][h],T[i][j]+T[j][h])
 assert max(T[i][i] for i in range(n))==0
 return T
moves={(turn,da,db):travel(turn,da,db) for turn,da,db in product(Sg,(-1,0,1),(-1,0,1))}
@lru_cache(None)
def exact(g0,a0,b0,k0):
 return tuple(i for i,s0 in enumerate(states) if all(not k or s==k for s,k in zip(s0,(g0,a0,b0,k0))))
@lru_cache(None)
def step(w0,turn,allowed):
 T=moves[turn]
 w=[bad]*len(states)
 for h0 in allowed:
  w[h0]=max((v+T[j][h0] for j,v in enumerate(w0) if v>=0 and T[j][h0]>=0),default=bad)
 return tuple(w)
@lru_cache(None)
def evaluations(t0,delta=-3072):
 t=Fr(t0)
 b=[384,0,0,1344,768,-384,96]
 m=[-32,-96,-1476,4204+delta,984,-68,-32,9,-3]
 def ev(v,n):
  return sum(comb(i,n)*v[i]*t**(i-n) for i in range(n,len(v)))
 r0=-ev(m,0)/ev(b,0)
 r1=(-ev(m,1)-ev(b,1)*r0)/ev(b,0)
 r2=(-ev(m,2)-ev(b,2)*r0-ev(b,1)*r1)/ev(b,0)
 def line(v,a=0,b=0,c0=0):
  from math import lcm
  u=list(map(Fr,(v,a,b,c0)))
  k=lcm(*[q.denominator for q in u])
  return norm(tuple(int(q*k) for q in u)+(0,0))
 return (line(t*r0,t,Fr(1,4),-t*t/4),line(r0+t*r1,1,0,-t/2),line(4*t*t*r1,0,-1,-t*t),line(4*r1+4*t*r2,0,0,-1))
extrema=[(535,537),(-975,-972),(455,457),(191,193)]
ls1=[['0.001','0.004','0.008','0.012','0.02','0.035','0.05','0.06','0.12','0.15'],['0.17','0.2','0.3','0.4','0.45','0.48','0.5','0.525','0.55'],['0.56','0.58','0.6','0.62','0.65','0.68','0.7','0.75','0.8','1','1.25','1.5','1.75','2','2.5','3'],['3.1','3.5','4','4.5','5','5.4'],['5.5','6','7','8','10','15','20','30']]

dscr=[((4,5),(-3,-2)),((-263,-261),(195,197)),((636,638),(-2636,-2635)),((107,109),(1670,1672))]
def parts0(row):
 # A=R'+ξ-zp/2, X=pR''-R'; B=4p²r'-zp²-y, Y=4p²r'-Zp².
 g,a,b,d=row
 Z=-Fr(d[0],d[3])
 X=-(a[0]+a[3]*Z)/a[1]
 Y=-(b[0]+b[3]*Z)/b[2] if b[2] else 0
 return (X,X),(Y,Y)
def chart(ls):
 q=[]
 old=((Fr(-1,12),)*2,(0,0))
 def put(turn,row,cut,ex):
  nonlocal old
  (x0,x1),(y0,y1)=old;(u0,u1),(v0,v1)=ex
  q.append((turn,row,cut,int(min(x0,u0)*D//1),int(-(-max(x1,u1)*D//1)),int(min(y0,v0)*D//1),int(-(-max(y1,v1)*D//1))))
  old=ex
 for i,seg in enumerate(ls):
  turn=(-1)**i
  for t0 in seg:
   row=evaluations(t0)
   put(turn,row,None,parts0(row))
  if i<4:
   put(turn,None,extrema[i],[[Fr(x,100) for x in p] for p in dscr[i]])
 return q
full=chart(ls1)
assert len(states)==12 and all(all(Fr(a)<Fr(b) for a,b in zip(seg,seg[1:])) for seg in ls1)
def dpcount(sg,sy,ls,box):
 xl,xh,yl,yh,zl,zh=box
 a0=sg(c(1,x=12));k0=sg(c(1,z=-1))
 init=exact(sy,a0,-sy,k0)
 w0=tuple(0 if h in init else bad for h in range(len(states)))
 for turn,row,dk,x0,x1,y0,y1 in ls:
  if dk:
   kc=(100*zh<dk[0]*D)-(100*zl>dk[1]*D)
   nxt=exact(0,0,0,kc)
  else:nxt=exact(*map(sg,row))
  da=(xl>x1)-(xh<x0)
  db=(yh<y0)-(yl>y1)
  w0=step(w0,(turn,da,db),nxt)
 ans=step(w0,(1,0,0),exact(1,1,1,1))[-1]
 assert ans>=0 and ans%2==(sy<0),(ans,box)
 return ans

# Exact isolators for the four moving extrema, away from all rational knots.
def test_extrema():
    points=[16043436,55629757,303846786,543363310]
    for j,(d0,zz,(xx,yy)) in enumerate(zip(points,extrema,dscr)):
        l=Q(d0,10**8);r=l+Q(1,10**8)
        assert q3(l)*q3(r)<0
        assert Q(ls1[j][-1].replace('.',''))/10**len(ls1[j][-1].partition('.')[2])<l
        assert Q(ls1[j+1][0].replace('.',''))/10**len(ls1[j+1][0].partition('.')[2])>r
        # Z=2q2/B^3; X=(p q2-q1 B)/B^3; Y=2p^3 U/(H B^3).
        for num,den,hh in [(2*q2,B**3,zz),(p*q2-q1*B,B**3,xx),(2*p**3*U,H*B**3,yy)]:
            for k,eps in [(hh[0],1),(hh[1],-1)]:
                f=(100*num-k*den)*eps
                assert f(l)*den(l)>0 and sturm(f,l,r)==0
test_extrema()
print('Four positive Z-prime cuts: rational isolators and X,Y,Z ranges pass.')

def allsg(seq,sg):
 v=sg(seq[0])
 if not v:return 0
 for a in seq[1:]:
  if sg(a)!=v:return 0
 return v
def exactscore(sg,seq):
 # Twice the score by telescoping, with the sign at infinity left symbolic.
 dirs=[]
 for fs,ts in seq:
  d=0
  if not allsg(fs,sg):
   for test in ts:
    d=allsg(test,sg)
    if d:break
   if not d:return None
  dirs.append(d)
 total=-dirs[0]*sg(seq[0][0][0])
 for i in range(1,len(seq)):
  coef=dirs[i-1]-dirs[i]
  sign=sg(seq[i][0][0])
  total+=coef*sign if sign else -abs(coef)
 return total,dirs[-1]
def paired(sg,seq,j):
 vals=[exactscore(sg,seq[i][j]) for i in range(2)]
 if None in vals:return -100
 # m,F both have degree 6; endpoints at infinity share the same sign.
 (a,b),(c,d)=vals
 sign=sg(seq[0][j][-1][0][-1])
 assert sign==sg(seq[1][j][-1][0][-1])
 score=a+c+((b+d)*sign if sign else -abs(b+d))
 assert score%2==0
 return score//2
def signscore(sg,seq,n):
 # Disjoint intervals with a forced favorable crossing.
 ct=0;sg0=0;dir0=0;known=set()
 for fs,ts in seq:
  a=sg(fs[0]);b=sg(fs[-1])
  if a and b==a and allsg(fs,sg):
   sg0=a;dir0=0;continue
  d=0
  for test in ts:
   d=allsg(test,sg)
   if d:break
  known.add(d)
  if not d:dir0=0;sg0=0;continue
  if d!=dir0:sg0=a
  if sg0==-d and b==d:ct+=1
  sg0=b or sg0
  dir0=d
 if n and len(known)==1 and 0 not in known:return next(iter(known))
 return -n+2*ct
def sparts(poly,tests,us):
 ff=cert(poly,us)
 tt=list(zip(*[cert(h,us) for h in tests]))
 return list(zip(ff,tt))
def seqbase(mesh):
 out=[]
 for sigma in (-1,1):
  pm,pn,pf,pt,ps=[negpoly(v,sigma) for v in (m,n,F,t,s)]
  # F_sigma'*sigma*(C5+T) has the sign of F_sigma'*t^3*(sigma C5 + sigma T)
  out.append((sparts(pm,[pn],mesh),sparts(pf,[pt,ps],mesh)))
 return out
coarse=seqbase(nodes([0,.25,.5,.75,1,1.25,1.5,2,2.5,3,4,5,6,8,10,16,None]))
extra=seqbase(nodes([0,1/64,1/32,1/16]+[Fr(i,64) for i in range(5,133)]+[Fr(i,32) for i in range(67,129)]+[5,6,7,8,12,16,32,None]))
fine=seqbase(nodes([0,1/32,1/16]+[Fr(i,8) for i in range(1,25)]+[Fr(i,4) for i in range(13,25)]+[7,8,9,10,12,16,24,32,48,64,None]))
frad=[]
for sigma,mid1,mid2 in [(-1,'1.94','1.95'),(1,'1.06','1.07')]:
 pf=negpoly(F,sigma)
 frad.append((cert(pf,nodes([0,Fr(mid2)/4,Fr(mid2)/2,Fr(mid2)*3/4,mid2])),
                 cert(pf,nodes([mid1,Fr(mid1)*3/2,Fr(mid1)*2,4,6,8,None]))))
def nfr(sg,i,zh):
 if zh*100<(-102 if not i else 273)*D:return 1
 a,b=frad[i]
 if all(allsg(seq,sg)==-1 for seq in a):return 1
 if all(allsg(seq,sg)==1 for seq in b):return 1
 return 3
def nmg(box):
 zl,zh=box[-2:]
 return 2 if 2*zh<=3*D or 25*zl>=112*D else 4
def mcap(sy,yl,yh,zl):
 if 4*yl>=-D:return 6
 if 6*yl > -5*D and 240*(42*yh*yh+14*zl*D)>65*(-180*D*D-8*48*yl*D):return 6
 return 6 if zl*10*D>9*yl**2 else 8
def cutsign(sg):
 return allsg(dcut,sg)
dcut=hom(G,pt('1.45087'),pt('1.45088'))
def scores(sg,sy,box,nu,depth=0):
 xl,xh,yl,yh,zl,zh=box
 m9=mcap(sy,yl,yh,zl)
 js=1 if cutsign(sg)==1 else -1
 nm=nmg(box)
 nf=[nfr(sg,i,zh) for i in [0,1]]
 def val(j5,j6):return 36+j5+j6+2*js-4*nu-2*m9
 j5=-nm;j6=-sum(nf)
 for seq in [coarse]+([fine] if depth>6 else [])+([extra] if depth>23 else []):
  if val(j5,j6)>0:break
  j6=max(j6,sum(signscore(sg,seq[i][1],nf[i]) for i in range(2)))
  if val(j5,j6)>0:break
  j5=max(j5,sum(signscore(sg,seq[i][0],0) for i in range(2))-nm)
  if val(j5,j6)>0:break
  j5=max(j5,paired(sg,seq,0))
  if val(j5,j6)>0:break
  j6=max(j6,paired(sg,seq,1))
 return val(j5,j6),(j5,j6,js,nu,m9,nm,tuple(nf))

def direct(box,nu,stats):
 # A second check of the exact interior value; never used to certify a whole box.
 xx,yy,zz=[Q(box[2*j]+box[2*j+1],2*D) for j in range(3)]
 def val(row):
  return P([a+b*xx+c0*yy+d*zz+e*zz**2+f*zz**3 for a,b,c0,d,e,f in row])
 G0,mm,nn,ff,tt,ss=map(val,(G,m,n,F,t,s))
 assert G0==6144*(-p*M1-B*(p*xx+yy/4-zz*p**2/4))
 assert mm==a9['mz'](zz)*8 and ff==a9['sextic'](yy,zz)
 assert not ((tt-ss)%ff)
 assert positive(G0)<=nu
 if stats:
  j5,j6,js,_,_,nm,nf=stats
  assert j5<=ta(mm,p*mm.derivative()*nn) and ta(mm)<=nm
  assert j6<=ta(ff,p*ff.derivative()*tt)
  assert positive(ff)<=nf[1] and positive(P([(-1)**i*v for i,v in enumerate(ff)]))<=nf[0]
  assert 2*js<=ta(D0,G0)+ta(D0,p*G0)
leafhash=hashlib.sha256()
def region(sy,counts):
 # Exact dyadic tree; both children, including common boundary, must terminate.
 start=(-3*D,32*D,0,50*D,-3*D//2,7*D) if sy>0 else (-3*D,32*D,-32*D,0,-3*D//2,7*D)
 queue=[(start,0)]
 cnt=Counter();depthmax=0;vol=0;visits=0
 def size(q):return (q[1]-q[0])*(q[3]-q[2])*(q[5]-q[4])
 while queue:
  box,depth=queue.pop()
  visits+=1;depthmax=max(depthmax,depth)
  sg=signs(box)
  nu=dpcount(sg,sy,full,box)
  if nu<=2:v,stats=2,None # J10, section 6
  else:v,stats=scores(sg,sy,box,nu,depth)
  if v>=2:
   cnt[0 if nu<=2 else nu]+=1
   leafhash.update((str((sy,box,nu,stats,v))+'\n').encode('ascii'))
   direct(box,nu,stats)
   vol+=size(box)
   continue
  assert depth<40,(box,stats)
  k=2*max(range(3),key=lambda i:(4,1,3)[i]*(box[2*i+1]-box[2*i]))
  mid=(box[k]+box[k+1])//2
  assert box[k]<mid<box[k+1]
  queue.append((box[:k]+(mid,)+box[k+1:],depth+1))
  queue.append((box[:k+1]+(mid,)+box[k+2:],depth+1))
 assert vol==size(start) and visits+1==2*sum(cnt.values()) and dict(cnt)==counts
 print('sign(y)=',sy,'visits,depth,leaves:',visits,depthmax,sum(cnt.values()),'nu<=2,3,4,5:',[cnt[i] for i in (0,3,4,5)])
region(1,{0:25,4:35})
region(-1,{0:72,3:334,5:137})
print('603 closed boxes, two open y-sides: 2I_A>=2. Interior Sturm checks agree.')
assert leafhash.hexdigest()=='01d9f3ae37f394881f3549af4a8eeb5aea0039a76780cf214c01786f2ebc82b0'
print('SHA256 leaf records:',leafhash.hexdigest())

if '--cross' in sys.argv:
 import a_index_zero as az
 sy=az.sp
 u=az.x;xx,yy,zz=sy.symbols('xi_J11 y_J11 z_J11')
 Hs=sy.Symbol('H')
 tau=az.names[34]
 r11,r13,r14=[az.names[i] for i in (30,32,33)]
 fill={az.names[i+7]:sy.Rational(str(S[i])) for i in range(15)}
 fill.update({r11:xx+3*yy/4+sy.Rational(1,3),r14:yy,r13:zz,tau:1,Hs:-1})
 def sym(row):
  return sum(u**j*(a+b*xx+c0*yy+d*zz+e*zz**2+f*zz**3) for j,(a,b,c0,d,e,f) in enumerate(row))
 assert not sy.expand(24*az.N.subs(fill)-sym(n))
 assert not sy.expand(8*az.M.subs(fill)-sym(m))
 ff,gg=[sy.fraction(q)[0].subs(fill) for q in (az.F,az.G)]
 assert not sy.expand(ff-sym(F))
 assert not sy.expand(3*(gg/u**2+2*ff)-sym(t))
 assert not sy.expand(3*(gg/u**2-4*ff)-sym(s))
 for row,dn,pow0 in [(az.N,5,5),(az.M,6,7)]:
  norm0=row.subs({tau:1,r11:r11/tau,r13:r13/tau,r14:r14/tau,u:u/tau},simultaneous=True)*tau**pow0
  assert not sy.expand(row-norm0)
  assert sy.Poly(row,u).degree()==dn
 high=az.buildpt(dict(enumerate(S[:15]+[Q(0)]*8+[Q(0),Q(0),Q(1),Q(1),Q(1)],7)))
 ar=az.setup(high)
 assert ar[0]==H and list(ar[5:8])==[B,p*M1,D0]
 assert [fn(high,H) for fn in az.build[-2:]]==[a9['E'],a9['Y']]
 assert [a9['primitive'](v) for v in az.lcalc(high,pretty=True)]==[a9['cache']['g51'],list(h51)]
 assert az.ray.signed(S[:15],az.pp,az.dd,az.bb,az.qq,51)==(3,4,1,-7)
 assert not any(az.names[i] in az.N.free_symbols for i in [7,8,9,*range(22,30),31])
 print('J11 original B,M,D,E,Y, L51 ray and unspecialized xi,y,z rows verified.')
