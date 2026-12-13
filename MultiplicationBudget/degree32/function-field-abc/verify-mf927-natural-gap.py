"""§927. Exact natural-weight and reciprocal remainder identities.
No numerical specialization of early tags, p, l, D, or the tilt parameter.
The closed §924 eliminant is a separate reusable certificate.
"""
from sympy import symbols, expand, S, sympify
if not __debug__: raise RuntimeError("assertions required")

def mul(A,B):
    out={}
    for i,v in A.items():
        for j,w in B.items(): out[i+j]=out.get(i+j,0)+v*w
    return out

def add(*parts):
    out={}
    for h,c,A in parts:
        for i,v in A.items(): out[i+h]=out.get(i+h,0)+c*v
    return out

def eq(f,g=0):
    assert expand(f-g)==0

# Reciprocal polynomials; the degree-12 term of D has been separated.
b,q=symbols("b q")
D0={0:1, **{i:symbols("d"+str(i)) for i in range(2,12)}}
C={0:1, **{i:symbols("c"+str(i)) for i in range(2,9)}}
p8,p10,p11,p12=symbols("pi8 pi10 pi11 pi12")
pi={i:-2*q*C.get(i-4,0) for i in (4,5,6,7,9)}
pi.update({8:p8,10:p10,11:p11,12:p12})
P0=add((0,1,D0),(0,1,pi))
Dv=add((0,1,D0),(12,b,{0:1}))
Pv=add((0,1,P0),(12,-b,{0:1}))
CP=mul(C,Pv)
Cpi=mul(C,pi)
J={}
for i in range(4,9):
    J[i]=expand(Cpi.get(i,0)-mul(D0,J).get(i,0))
Bj=add((0,1,mul(D0,J)),(0,-1,Cpi))
assert all(expand(Bj.get(i,0))==0 for i in range(9))

# E=[W/D0] through 20.  Its free coefficients triangularly parametrize
# W9 and W13,...,W20; W1,...,W8,W10,...,W12 vanish.
E={i:symbols("E"+str(i)) for i in [9,*range(13,21)]}
E[11]=-D0[2]*E[9]
E[12]=-D0[3]*E[9]
W={i:expand(v) for i,v in mul(D0,E).items() if i<=20}
W.update({i:symbols("W"+str(i)) for i in range(21,33)})
assert all(W.get(i,0)==0 for i in range(13) if i!=9)
Y=add((0,1,W),(0,1,mul(D0,mul(C,P0))))
high=add((0,1,mul(Dv,CP)),(0,-1,Y))
for i in (9,13,14,15,17): eq(high[i],-W[i])
for i in range(13):
    if i!=9: eq(high.get(i,0))
quot=add((0,1,CP),(0,1,E),(12,-b,J))
assert max(quot)==20
R=add((0,1,Y),(0,-1,mul(Dv,quot)))
R0=add((0,1,W),(0,-1,mul(D0,E)))
rhs=add((0,1,R0),(12,b,Bj),(12,-b,E),(24,b**2,C),(24,b**2,J))
for i in range(33):
    eq(R.get(i,0),rhs.get(i,0))
    if i<=20: eq(R.get(i,0))
print("PASS exact reciprocal division through 32; all five high rows")

def low(n):
    c=C[8-n] if n in (3,5,6) else 0
    return expand(R[32-n]-c*R[24])
for n in (3,5,6,7,9,10,11):
    assert low(n).coeff(b,2)==0
eq(low(11).coeff(b)-high[9],Bj[9])
zero_high={E[i]:0 for i in (9,13,14)}
def lead(n): return low(n).coeff(b).subs(zero_high)
for n in (7,9,10): eq(lead(n),Bj[20-n])
eq(lead(6),Bj[14]-C[2]*Bj[12])
# Raw column correction: multiply H17 by d2=x, not by one.
target=lead(3)+(D0[2]*high[15]-high[17]-C[8]*high[9]).subs(zero_high)
eq(target,Bj[17]-C[5]*Bj[12])
print("PASS low rows, tilt inputs and target; no b^2 remainder")

# Restore the exact original d5 constraint and triangular coefficients.
x,y,F,U,G,D,A,P,f4,f6=symbols("x y F U G D A P F4 F6")
d={0:1,1:0,2:x,3:y*D,4:P,5:x*y*(G-6*D+3*D*F+3*U-2*F*U)/3,6:x*A}
freeze={2:x*F,3:y*U,4:f4,5:x*y*G,6:x*f6}
c={0:1,1:0}
pp={0:1,1:0}
for i in range(2,7):
    pp[i]=d[i]-2*q*c.get(i-4,0)
    c[i]=expand(freeze[i]-mul(d,mul(c,pp)).get(i,0))
rep={**{D0[i]:d[i] for i in range(2,7)},**{C[i]:c[i] for i in range(2,7)}}
eq(Bj[9].xreplace(rep),-2*x*y*q*(45*D*F-120*D-16*F*U-G+45*U)/3)
def at(z):return expand(sympify(z).xreplace(rep).subs(q,0))
eq(at(Bj[13]-C[3]*Bj[10]-C[2]*Bj[11]))
eq(at(Bj[10]),p8*(x-c[2])-p10)
eq(at(Bj[11]),p8*(y*D-c[3])-p11)
sol={p10:p8*(x-c[2]),p11:p8*(y*D-c[3])}
Lam=3*A+(1-F)**3*x**2+3*(2-F)*P+(2*F-3)*f4-f6
eq(at(Bj[14]-C[2]*Bj[12]).subs(sol),p8*(x*Lam+y**2*(3*D**2-3*D*U+U**2)))
eq(at(target).subs({p8:0,p10:0,p11:0}))
print("PASS q pivot, derived B10/B11, pi8 pivot and leading cancellation")

# Grade of class representative x^i y^j under weights 2,3.
weight=(0,5,2,3)
def grade(h):
    return (h-weight[h%4])//4
for h in range(2,33):
    r=grade(h)
    assert r>=0 and h==4*r+weight[h%4]
    # e<2, m<4: for r>0, h-weight[h%4] >= 4*r > m*r.
    # r=0 gives exactly Y2,Y3,Y5, with Y3 the unit.
    if not r: assert h in (2,3,5)
for n,w in ((11,1),(7,2),(10,2),(9,2),(6,3),(5,3),(3,3)):
    assert grade(20-n)==w and grade(32-n)==w+3
print("PASS support gap 3 including original L9,L10; no assertion outside the stated chart")
