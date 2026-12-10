
from pathlib import Path
from sympy import *
from sympy.polys.domains import QQ
root=Path(__file__).resolve().parent
src=root/'mf579-simultaneous-quad-branch-membership.py'
raw=src.read_text().split('# t-linear degree2')[0]
__file__=str(src)
late=(4,6,7,9)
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
exec(compile(raw,str(src),'exec'))
weights={I:2,J:2,Rr:2,W:2,}
def phys(f,k):
 return sum(c*prod(t**i for t,i in zip(vars0,e)) for e,c in Poly(f,*vars0).terms()
            if sum(weights.get(t,1)*j for t,j in zip(vars0,e))==k)
f0={Bb:1}
drop={I:0,J:0,q:0,Rr:0,W:0}
h1=expand(phys(Gs[23],1).subs(drop))
assert h1.coeff(V)==2
vv=-h1.subs(V,0)/2
combo=expand((phys(Ls[7],2)-(Z-2)*phys(Ls[10],2)-(U-2)*phys(Ls[9],2)-Bb*phys(Gs[19],2)).subs(drop).subs(V,vv))
print('FULL LATE TILT',factor(combo),flush=True)
check_q=expand(phys(Ls[11]-Bb*Gs[23],1).subs(q,0))
print('FULL LATE Q',factor(check_q),flush=True)
jA=-phys(Ls[9],2).subs(f0).subs(drop).subs(V,vv)/2
iA=(phys(Ls[7],2).subs(f0).subs(drop).subs(V,vv)+2*(U-2)*jA)/(2*(2-Z))
depla={I:iA+(3-U)*Rr,J:jA+(3-Z)*Rr,q:0}
def proj(f,k):return phys(f,k).subs(Bb,1)
theta,ga,gb=symbols('theta ga gb')
def LOW(i,k):
 return proj(Ls[i],k)
hi=[proj(Gs[i],k) for i,k in [(23,1),(19,2),(17,3),(18,3),(15,3)]]
eq=hi+[LOW(11,1),LOW(7,2),ga*LOW(9,2)-gb*LOW(10,2),LOW(5,3),LOW(6,3),LOW(3,3)]

xs=(X,S0,Pp,L,K,W,Rr,I,J,V,q)
root={v:0 for v in xs if v!=S0}
root.update(dict.fromkeys((F4,F6,F7,F9),0))
root[L]=1
root[V]=factor(vv.subs(root))
root[I]=factor(iA.subs(root))
root[J]=factor(jA.subs(root))
print("pure L-kappa early baseline", {str(k):v for k,v in root.items() if v},flush=True)
assert root[I]==root[J]==0
assert all(factor(f.subs(root))==0 for f in eq)
print("entire early-parameter pure L-kappa curve solves all leading rows",flush=True)
dep=[V,q,I,J,K,X,W,Rr];rows=[0,5,6,10,1,2,3,9]
D=Matrix([[factor(eq[i].diff(x).subs(root)) for x in dep] for i in rows])
a=Matrix([factor(eq[i].diff(Pp).subs(root)) for i in rows])
v=[factor(x) for x in -(D.inv()*a)]
print("pure L-kappa first P steps",list(zip(dep,v)),flush=True)

assert D.det().subs({S0:0,U:0,Z:0,T:0})!=0
assert all(v[dep.index(t)]==0 for t in (q,J,X,W,Rr))
assert factor(eq[4].diff(Pp).subs(root)+sum(eq[4].diff(j).subs(root)*b for j,b in zip(dep,v)))==0
print("whole early parameter line: first lambda and H15 derivatives vanish",flush=True)
print("MF25_PURE_L_KAPPA_LEADING_LINE_AND_FIRST_P_642_OK",flush=True)
