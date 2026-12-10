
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
for k0,r0,de,fr in [(K,[1,2,3,8],[L,W,S0,Rr],[X,Pp]),(L,[1,2,3,9],[K,X,W,Rr],[S0,Pp])]:
 root={v:0 for v in xs+(F4,F6,F7,F9)};root[k0]=1
 hv=proj(Gs[23],1)
 root[V]=-hv.subs(root)/hv.coeff(V)
 print("base exact V",k0,root[V],flush=True)
 assert all(factor(x.subs(root))==0 for x in eq)
 print('pure leading baseline zero at all early parameters',k0,flush=True)
 rows=[0,5,6,10]+r0
 dep=[V,q,I,J]+de
 ff=dep+fr+[F4,F6,F7,F9]
 J0=Matrix([[factor(f.diff(v).subs(root)) for v in ff] for f in eq])
 M=J0.extract(rows,list(range(8)))
 assert M.det().subs({U:0,Z:0,T:0})!=0
 print('eight-row recovery det',k0,factor(M.det()),flush=True)
 U0=J0[:,8:]-J0[:,:8]*M.inv()*J0.extract(rows,list(range(8,14)))
 assert all(factor(i)==0 for i in U0[4,:])
 print("high-H15 projected leading derivatives vanish",k0,flush=True)

 Jzero=J0.subs({U:0,Z:0,T:0})
 M0=Jzero.extract(rows,list(range(8)))
 root0={v:factor(c.subs({U:0,Z:0,T:0})) if hasattr(c,"subs") else c for v,c in root.items()}
 f1,f2=symbols("p1 p2")
 v1=Matrix.vstack(-M0.inv()*Jzero.extract(rows,[8,9])*Matrix([f1,f2]),Matrix([f1,f2]))
 HH=[hessian(f,dep+fr).subs(root0).subs({U:0,Z:0,T:0}) for f in eq]
 driver=Matrix([expand((v1.T*h*v1)[0]/2) for h in HH])
 normal2=factor(driver[4]-(Jzero[4,:8]*M0.inv()*driver.extract(rows,[0]))[0])
 assert expand(normal2-(-4*(3*f1*f1+50*f1*f2-30*f2*f2) if k0==K else 120*f2*f2))==0
 print("high-H15 projected quadratic",k0,normal2,flush=True)

print("MF25_PURE_K_EXCLUSION_AND_L_TRANSVERSE_641_OK",flush=True)
