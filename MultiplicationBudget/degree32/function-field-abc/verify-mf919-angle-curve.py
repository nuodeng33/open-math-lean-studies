"""MF-25: exact closed leading-angle curve for the §868 A front.

Let a=A, p=P/A, l=L/A, D the original angle. Use the exact low
polynomial remainder and the seven regular recovered equations.
At a=0 and vanishing early and late inputs, the residual eighth
equation T0 and angular H17_0 are linear in D. Their eliminant
is a nonzero constant times U*l*(l+6p+3)*G, with deg_l G=8.
Near the guarded center D=2U/5 and p=l=0 the l=0 factor is
extraneous for p!=0: T0 would give D=3U/8. The other explicit
factor is a unit. In l=p^2*lambda, G/p^2 has value
1215*(lambda+1) at p=0, so there is a unique regular formal
or analytic germ at lambda=-1. Recover D rationally via T0,
whose D coefficient after dividing p^2 is a unit there.
Any generic mixed coefficient can now be restricted to this
germ by rational substitution and polynomial normal form, not
a growing finite p jet. This is an algebraic reduction in one
original chart, not an endpoint exclusion or global parity.
"""
from pathlib import Path
from subprocess import run
from sys import argv, executable
from tempfile import TemporaryDirectory

def sub(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)

def main(scope):
    gen=(scope/"mf910-AK-second-late-axis/generate.py").read_text()
    gen=sub(gen,"early={}","early={v:0 for k,v in ys.items() if k!=3}")
    gen=sub(gen,"keep=[(e,c) for e,c in out.items() if sum(i*j for i,j in zip(e,weight))<=6]","keep=list(out.items())")
    gen=sub(gen,"full-with-Y9-Y10-second-late.pkl","angular-full.pkl")
    sj=(scope/"mf890-AK-actual-moving-angle-strip/scout.py").read_text()
    sj=sub(sj,"mf824-q-falls-low-D-fixed.pkl","angular-full.pkl")
    sj=sj[:sj.index("from sympy import sympify")]+sj[sj.index("diff0="):sj.index("es=[0]+six")]
    sj+="""
from sympy import resultant
T=factor(at(n0[5]))
Hp=Poly(H[17].subs(frozen,simultaneous=True).subs(sub,simultaneous=True),a)
H0=factor(at(Hp.nth(3)))
t=fraction(T)[0]; hx=fraction(H0)[0]
assert Poly(t,D).degree()==Poly(hx,D).degree()==1
G0=Poly(cancel(resultant(t,hx,D)/(U*l0*(l0+6*p0+3))),p0,l0)
G=G0.primitive()[1].as_expr()
lam=symbols('lambda')
L=Poly(expand(G.subs(l0,p0**2*lam)),p0)
assert L.nth(0)==L.nth(1)==0 and G0.degree(l0)==8
assert L.nth(2) in (1215*(lam+1),-1215*(lam+1),1215*lam+1215,-1215*lam-1215)
TG=Poly(t,D)
DD=-TG.nth(0)/TG.nth(1)
assert cancel(DD.subs(l0,0))==3*U/8
coef=cancel(TG.nth(1).subs(l0,p0**2*lam)/p0**2)
assert coef.subs({p0:0,lam:-1})!=0
assert cancel(DD.subs(l0,p0**2*lam)).subs({p0:0,lam:-1})==2*U/5
print('PASS exact degree-eight angular germ and unit reconstruction')
print('Closed angular polynomial',G)
"""
    with TemporaryDirectory() as tmp:
        wd=Path(tmp)
        (wd/"g.py").write_text(gen)
        (wd/"s.py").write_text(sj)
        for f,args in ((wd/"g.py",[scope]),(scope/"mf698-q-falls-generic/high.py",[]),(wd/"s.py",[scope])):
            run([executable,f,*args],cwd=wd,check=True)

if __name__=="__main__":
    main(Path(argv[1]).resolve() if len(argv)>1 else Path(__file__).resolve().parent)
