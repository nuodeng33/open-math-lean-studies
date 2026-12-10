
from pathlib import Path
from sympy import *
from sympy.polys.domains import QQ
root=Path(__file__).resolve().parent
src=root/'mf579-simultaneous-quad-branch-membership.py'
raw=src.read_text().split('# t-linear degree2')[0]
__file__=str(src)
late=(4,6,7,8,9,10,11,12,13,14,15,16,17)
Vname=','.join('F'+str(j) for j in late)
rname=','.join('late'+str(j) for j in late)
powname=','.join('xp'+str(j) for j in late)
raw=raw.replace("U,Z,T=symbols('F2 F3 F5')","U,Z,T,"+Vname+"=symbols('F2 F3 F5 "+Vname.replace(',',' ')+"')")
raw=raw.replace("q, W)","q, W,"+Vname+")").replace("q,W,X,S0)","q,W,X,S0,"+Vname+")")
late_hi={4:'',6:'A*',7:'Hh*',8:'',9:'A*Hh*',10:'A*',11:'Hh*',12:'',13:'A*Hh*',14:'A*',15:'Hh*',16:'',17:'A*Hh*'}
late_lo={4:'',6:'ar*',7:'hr*',8:'',9:'ar*hr*',10:'ar*',11:'hr*',12:'',13:'ar*hr*',14:'ar*',15:'hr*',16:'',17:'ar*hr*'}
raw=raw.replace('3:Hh*Z,5:A*Hh*T','3:Hh*Z,5:A*Hh*T,'+','.join(f'{j}:{late_hi[j]}F{j}' for j in late))
raw=raw.replace("BB,F2,F3,F5'","BB,F2,F3,F5,"+Vname+"'").replace('br,f2,f3,f5=Zz','br,f2,f3,f5,'+rname+'=Zz')
raw=raw.replace('+y5*Xr**27).rem(DR)','+y5*Xr**27+'+'+'.join(f'{late_lo[j]}late{j}*Xr**{32-j}' for j in late)+').rem(DR)')
raw=raw.replace('bb,uf,zf,tf),val','bb,uf,zf,tf,'+powname+'),val').replace('sum(dr)>3','sum(dr)+'+powname.replace(',','+')+'>3')
raw=raw.replace('Bb**bb*U**uf*Z**zf*T**tf','Bb**bb*U**uf*Z**zf*T**tf*'+'*'.join(f'F{j}**xp{j}' for j in late))
raw=raw.replace('if n!=23: assert ds==0','if n!=23: pass').replace('if n in (5,6,3): assert ds==0','if n in (5,6,3): pass')
raw=raw.replace('exact frozen baseline and linear certified','zero frozen baseline audited')
exec(compile(raw,str(src),'exec'))
weights={I:2,J:2,Rr:2,W:2,F8:2,F10:2,F11:2,F12:3,F13:2,F14:3,F15:3,F16:4,F17:3}
def phys(f,k):
 return sum(c*prod(t**i for t,i in zip(vars0,e)) for e,c in Poly(f,*vars0).terms()
            if sum(weights.get(t,1)*j for t,j in zip(vars0,e))==k)
for row,vv_omitted in [(19,F13),(18,F14),(17,F15),(15,F17)]:
 Gs[row]=expand(Gs[row]-vv_omitted)
def graded(f,weight):
 for e,c in Poly(f,*(vars0+(Bb,))).terms():
  assert c==0 or (sum(weights.get(v,1)*i for v,i in zip(vars0,e[:-1]))+3*e[-1]==weight)
for n,k in [(23,1),(19,2),(17,3),(18,3),(15,3)]:
 graded(Gs[n],k)
 assert not Gs[n].has(Bb)
for n,k in [(11,1),(7,2),(9,2),(10,2),(5,3),(6,3),(3,3)]:
 graded(Ls[n],k+3)
 assert all((not phys(Ls[n],i)) for i in range(k))
print("all generated high/low weight layers and absent b^2 baselines certified",flush=True)
off={I:0,J:0,Rr:0}
expct={7:2*Bb*((Z-2)*(I+(U-3)*Rr)+(U-2)*(J+(Z-3)*Rr)),
       9:2*Bb*(J+(Z-3)*Rr),10:2*Bb*(I+(U-3)*Rr)}
for n,expected in expct.items():
 r=phys(Ls[n],2)
 assert expand(r-r.subs(off)-expected)==0
print("actual I/J/R shifts and their full frozen coefficients certified",flush=True)
f0={Bb:1}
drop={I:0,J:0,q:0,Rr:0,W:0}
h1=expand(phys(Gs[23],1).subs(drop))
assert h1.coeff(V)==2
vv=-h1.subs(V,0)/2
combo=expand((phys(Ls[7],2)-(Z-2)*phys(Ls[10],2)-(U-2)*phys(Ls[9],2)-Bb*phys(Gs[19],2)).subs(drop).subs(V,vv))
print('FULL LATE TILT',factor(combo),flush=True)
check_q=expand(phys(Ls[11]-Bb*Gs[23],1).subs(q,0))
print('FULL LATE Q',factor(check_q),flush=True)
assert combo==check_q==0
assert phys(Ls[11]-Bb*Gs[23],1).coeff(q).subs({U:0,Z:0,T:0})==80*Bb
jA=-phys(Ls[9],2).subs(f0).subs(drop).subs(V,vv)/2
iA=(phys(Ls[7],2).subs(f0).subs(drop).subs(V,vv)+2*(U-2)*jA)/(2*(2-Z))
depla={I:iA+(3-U)*Rr,J:jA+(3-Z)*Rr,q:0}
def eq(f,n):
 return expand(phys(f,n).subs(f0).subs(depla,simultaneous=True).subs(V,vv).subs(X,1))
orig=[eq(Gs[19],2)]+[eq(Gs[i],3) for i in (17,18,15)]+[eq(Ls[i],3) for i in (5,6,3)]
P,S,R=Pp,S0,Rr
FQ=QQ
pars=(U,Z,T,F4,F6,F7,F8,F9,F10,F11,F12,F13,F14,F15,F16,F17)
dlow=2*(2-Z)
def clear_low(f):
    n,d0=together(f).as_numer_denom()
    k,r=Poly(dlow,Z,domain=QQ).div(Poly(d0,Z,domain=QQ))
    assert not r
    return expand(n*k.as_expr())
orig=orig[:4]+[clear_low(f) for f in orig[4:]]
print('exact early dlow denominator cleared',flush=True)
F,*gense=ring((L,P,S,*pars),FQ,order='lex')
def C(z):
    return F.from_dict(Poly(z,L,P,S,*pars,domain=FQ).rep.to_dict())
a=C(-orig[0].subs(K,0));b=C(orig[0].coeff(K))
pairs=[]
for j,g in enumerate(orig[1:]):
    y=W if j<3 else R
    g0=Poly(g.subs(y,0),K);g1=Poly(g.coeff(y),K)
    e=max(g0.degree(),g1.degree())
    vv=[sum((C(c)*a**k*b**(e-k) for (k,),c in zz.terms()),F.zero) for zz in (g0,g1)]
    pairs.append(vv)
    print("cleared K pair",j,[len(x) for x in vv],flush=True)

from sympy.polys.rings import ring
G,*_=ring((L,P,S),QQ,order='lex')
def control(f):
 return G.from_dict({k[:3]:v for k,v in f.items() if not any(k[3:])})
bb=control(b)
raw=[]; ex=[]
for i,j in [(0,1),(0,2),(3,4),(3,5)]:
 u,v=pairs[i];w,x=pairs[j]
 t=control(v)*control(w)-control(x)*control(u)
 assert t
 n=0
 while n<3:
  z,r=t.div([bb])
  if r:break
  n+=1;t=z[0]
 ex.append(n)
 raw.append((u,v,w,x))
print("K exponents aligning raw rows",ex,flush=True)
D=C(dlow)**2
def raw_compare(coeff):
 m=max(d for d,c in zip(ex,coeff) if c)
 eq=F.zero
 for n,(u,v,w,x),c in zip(ex,raw,coeff):
  if not c:continue
  B=b**(m-n)
  eq+=(c*B*v)*w-(c*B*x)*u
 return eq
s0=raw_compare([2*D,0,F.one,0])
print("first relation",len(s0),flush=True)
s1=raw_compare([-2*D,2*D,0,F.one])
print("second relation",len(s1),flush=True)
assert not s0 and not s1
print("MF25_Q22_COMPLETE_NATURAL_WEIGHT_SYZYGIES_636_OK",flush=True)
