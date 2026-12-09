from pathlib import Path
from sympy import resultant
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())

sub0={a:0,l:1}
even=[expand(f.subs(sub0,simultaneous=True)) for f in [e6,e10]]
A10=even[1].coeff(b)
assert A10==2*i-6
P2=-3*r*r-6*r+7
assert expand(even[1].subs(i,3)-P2)==0 and Poly(P2,r,domain=QQ).is_irreducible
xbase=-even[1].subs(b,0)/A10
numer=lambda f:cancel(f).as_numer_denom()[0]
Y1=numer(even[0].subs(b,xbase))
M=Hmix.subs(sub0,simultaneous=True)
Bv=-src.subs(sub0,simultaneous=True)
F0=factor(M.det(method='domain-ge'))
assert F0!=0
Vs=[]
for j in range(4):
    Mj=M.copy()
    Mj[:,j]=Bv
    Vs.append(factor(Mj.det(method='domain-ge')))

Fd=Poly(numer(F0.subs(b,xbase)),i,r,domain=QQ)
Dres=Poly(resultant(Y1,Fd.as_expr(),i),r,domain=QQ)
print('275 singular a=0 F degrees',Fd.total_degree(),Dres.degree(),flush=True)
Vproj=Dres
shift=[]
for j,V0 in enumerate(Vs):
    N0=Poly(numer(V0.subs(b,xbase)),i,r,domain=QQ)
    shift.append(N0)
    P=Poly(resultant(Y1,N0.as_expr(),i),r,domain=QQ)
    Vproj=Vproj.gcd(P)
    print('275 singular a=0 augmented',j,P.degree(),'gcd deg',Vproj.degree(),flush=True)
Fproj=Vproj.sqf_part().factor_list()[1]
print('275 singular a=0 projection irreducibles',[(f.monic().as_expr(),f.degree()) for f,_ in Fproj],flush=True)

guard=Poly(i-3,i,r,domain=QQ)
for pp,ee in Fproj:
    if pp.degree()%2:
        G=groebner([Y1,Fd,*shift,pp.as_expr()],i,r,domain=QQ)
        z0=G.reduce(guard.as_expr())[1]
        z1=1
        for k0 in range(1,6):
            z1=G.reduce(expand(z1*guard.as_expr()))[1]
            if z1==0:break
        print('275 singular a=0 odd projection',pp.degree(),'guard gone',z1==0,'basis',len(G),flush=True)
print('275 singular a=0 finished',flush=True)

assert len(Fproj)==1 and Fproj[0][0].degree()==2
assert Fproj[0][0].monic()==Poly(P2,r,domain=QQ).monic()
print('275: the a=0 original low mixed pivot is nonzero at all odd high-e double-unit places.')
