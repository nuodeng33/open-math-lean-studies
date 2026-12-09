"""Exact critical tied residue corrections and incompatible low rows."""
from pathlib import Path
from sympy import cancel,resultant
exec(Path(__file__).with_name('outer-beta3-early-even-fast-q-ridge-low-odd.py').read_text())
def endpoint_strict(expr, bound):
    assert all(u+Q(2,3)*v>bound for u,v in monomials(expr))
endpoint_strict(uT.nth(0)+Q(3,8)*d[2]**2*Y[3],Q(13,3))
endpoint_strict(V.nth(0)-Q(9,2)*d[2]**3*Y[3]-2*d[4]*delta,5)
endpoint_strict(V.nth(1)+Q(3,4)*d[6]+Q(31,2)*d[2]*d[4],Q(2,3))
# The first-E R7 term equals Y3/4 times the first-E R10
# for the full exact quartic D, before specializing its residue.
Dfull=P0(x0**12+p1*x0**8+r1*x0**4+b1)
Efull=P0(a1*x0**10+l1*x0**6+i1*x0**2)
Hfull=P0(U1*(3*x0**9+2*p1*x0**5+r1*x0)/8)
Tfull=P0(U1*(2*a1*x0**7+l1*x0**3)/8)
QB0= P0(x0**32).quo(Dfull)
QB1,RB1=divmod(-Efull*QB0,Dfull)
Qodd0=(P0(U1*x0**29)-Hfull*QB0).quo(Dfull)
Rodd1=(-Efull*Qodd0-Hfull*QB1-Tfull*QB0).rem(Dfull)
assert expand(Rodd1.nth(7)-U1*RB1.nth(10)/4)==0
x2,bb2,rr2,LL,II,AA,FF,MM,KK,JJ,VV,du2,Th,zz2=symbols('x2 b2 r2 LL II AA FF MM KK JJ VV du2 Th zz2')
def P2(g):
    return Poly(g,x2)
D2=P2(x2**12+rr2*x2**4+bb2); E2=P2(x2**10+LL*x2**6+II*x2**2)
H00=P2((3*x2**9+rr2*x2)/8); H02=P2(MM*x2**9/8+KK*x2**5+JJ*x2/8)
T01=P2((2*x2**7+LL*x2**3)/8); T03=P2(du2*x2**7+VV*x2**3)
EQ=[]; ER=[]; OR=[]
QE0=P2(0); QO0=P2(0)
for jj in range(4):
    even=(P2(x2**32) if jj==0 else P2(AA*x2**30) if jj==3 else P2(0))-E2*QE0
    QE0,RE0=divmod(even,D2); EQ.append(QE0); ER.append(RE0)
    odd=(P2(x2**29) if jj==0 else P2(FF*x2**27) if jj==3 else P2(0))-E2*QO0-H00*EQ[jj]
    if jj>=1: odd-=T01*EQ[jj-1]
    if jj>=2: odd-=H02*EQ[jj-2]
    if jj==3: odd-=T03*EQ[0]
    QO0,RO0=divmod(odd,D2); OR.append(RO0)
assert OR[0].nth(9)==0
R5c=expand(OR[2].nth(5)-ER[2].nth(8)/4+MM*ER[0].nth(8)/4)
assert R5c.coeff(JJ)==-3*rr2**2/8
Jvalue=expand(-R5c.subs(JJ,0)/R5c.coeff(JJ))
thval=-(48*bb2**2+36*rr2**3)/(3*bb2*rr2**2)
subc={II:rr2/3-2*bb2*LL/rr2,MM:5*Th/128,KK:Q(11,48),VV:-Q(5,4),
      du2:-105*Th/512,FF:7*AA/8-75*Th/128}
Pz=17280*zz2**4+36000*zz2**3+12664*zz2**2+4302*zz2+1215
Qz=1520*zz2**3+1016*zz2**2+1503*zz2+621
P11=-(rr2**12)*Pz.subs(zz2,bb2**2/rr2**3)/(54*bb2*(4*bb2**2+3*rr2**3)**3)
P7=2*rr2**11*Qz.subs(zz2,bb2**2/rr2**3)/(9*(4*bb2**2+3*rr2**3)**3)
for test,rhs in ((OR[3].nth(11),P11),(OR[3].nth(7)-ER[3].nth(10)/4,P7)):
    reduced=test.subs(JJ,Jvalue).subs(subc,simultaneous=True).subs(LL,64/(3*Th)).subs(Th,thval)
    assert cancel(reduced-rhs)==0
assert Poly(Pz,zz2).gcd(Poly(Qz,zz2)).degree()==0
assert resultant(Pz,Qz,zz2)==-2529878079429646032568320
print('233: the e=2/3 tied point would be a common root of coprime quartic and cubic in b²/r³.')
