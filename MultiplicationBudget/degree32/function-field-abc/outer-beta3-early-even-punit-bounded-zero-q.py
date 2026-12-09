"""Recover the odd leading profile at bounded q with zero residue."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-punit-pole-rigidity.py').read_text())

H0,K0,JH,V0=symbols('HH0 KH0 JH0 VH0')
shift={h:3*U/8+H0,k:U/4+K0,J0:r*U/8+JH,v:U*l/8+V0}
def g(n):
    F=sum(row.subs(p,1)*t**j for (nn,(ii,j)),row in out.items() if nn==n and ii==0)
    return expand(F.subs(shift,simultaneous=True))

E18=(10+6*t)*a+(3*t-15)*l
H18zero=Poly(H[18].subs(d[5],D7exact),q,t)
for (jj,jt), Cij in H18zero.terms():
    if jj!=0:
        continue
    first=0
    for powers, value in Poly(Cij,*conv).terms():
        base=sum(conv[z][1]*j for z,j in zip(conv,powers))
        inc=sum(conv[z][2]*j for z,j in zip(conv,powers))
        assert base>=0 and base+2*inc>=2
        if (base,inc)==(0,1):
            for z,j in zip(conv,powers):
                value*=conv[z][0]**j
            first+=value
    assert expand(first.subs(p,1)-Poly(E18,t).nth(jt))==0

assert expand(g(17)-(10+6*t)*H0-(3*t-15)*K0)==0
assert expand(g(23)-2*((18*a-3*l)*H0-3*a*K0+V0))==0
assert expand(g(19)-2*((30*a-3*l)*H0-(3*a+3*l)*K0-V0))==0
assert expand(g(15).subs({H0:0,K0:0,V0:0})-U*E18/2)==0
D={H0:a,K0:l,V0:6*a*l-18*a*a,U:0}
Q19=expand(g(19).subs(D,simultaneous=True))
Q15=expand(g(15).subs(D,simultaneous=True))
assert expand(Q19+6*(l*l+4*a*l-16*a*a))==0
assert gb1([z.subs(a,1) for z in (E18,Q19,Q15)],(t,l))
print('261: H18 plus three high residuals forbid any nonzero odd difference at q=0.')
assert gb1([z.subs({a:0,l:1}) for z in [e6,e10,*list(Hmix[:,2])]],(i,b,r))
print('261: low rows recover J0 on both non-pure-i charts, including a=0.')
