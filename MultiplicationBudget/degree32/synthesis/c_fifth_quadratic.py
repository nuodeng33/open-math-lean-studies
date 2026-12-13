"""Strict quadratic physical head in the vertical C factor for Y5.
Keep four weighted terms without specializing Y.
"""
import sympy as sp
from c_mixed_vertical import A,B,D,T,Y,C,y,chi,t3,t5,t6,R11,series,zero,qs
rem1=y.copy()
for i in range(25):
    for j in range(1,9):
        rem1[i+j]-=C[j]*rem1[i]
tc=series(1,12)
def diff(k):return rem1[24-k]-sum((tc[i]*tc[24-k-i] for i in range(12-k,13)),zero)
r7,r9,r10,r11=map(diff,(7,9,10,11))
assert r11==R11
k=(T-3*A)/2
l=(Y-3*B)/2
h=chi-A*l-B*k+2*k*l
g=t3-l*t6-k*t5
j7=r7-A*r9-B*r10+(A**2-D)*r11
a,d,v,x,b,c0,r=sp.symbols("a d v x b c r")
t,j=sp.symbols('T J')


# t^6 U = 1; v = t^4*(raw linear slot).
# First divide odd equations by t^3; the remaining powers are in r=t^2.
def exp(f,odd=1,n=1):
 ss=0
 for mm,cf in f.to_dict().items():
  A0,B0,D0,U0,V0,C0,T0,Y0,J0,P4,*pi=mm
  assert U0>=V0
  rr=T0+J0+2*P4+sum((i//2 if i%2==0 else (i-3)//2)*e for i,e in enumerate(pi,6))
  nn=(B0+V0+Y0+J0+sum(pi[1::2])-odd)
  assert nn%2==0 and nn>=0
  rr+=nn//2*3
  dd=rr+A0+D0+V0+C0
  for ii in range(min(n-dd,B0)+1):
   ss+=sp.Rational(str(cf))*sp.binomial(B0,ii)*a**A0*b**(B0-ii)*x**ii*d**D0*v**V0*c0**C0*t**T0*(5*b)**Y0*j**J0*sp.Symbol('p4')**P4*sp.prod(sp.Symbol('p'+str(i))**jj for i,jj in enumerate(pi,6) if jj)*r**rr
 return sp.expand(ss)


f0,f1,f2=qs[:3]
r5,r6,r8,r3=map(diff,(5,6,8,3))
# pi(-2*C*N-R) in c-finite-projection.md.
n2,n1=-r10/2,-r9/2
def cn(i):
    return -2*(C[10-i]*n2+C[9-i]*n1)
b6,b5,b3=[cn(i)-ri-ci*(cn(8)-r8) for i,ci,ri in [(6,A,r6),(5,B,r5),(3,chi,r3)]]


def jet(f,odd,n,w=(2,2,2,2)):
    # Weights a,c,x,v are given by w. r has weight 2 and d has weight 1.
    # All positive, so truncation at ordinary degree n suffices.
    h0=sp.Symbol("h0")
    wa,wc,wx,wv=w
    tags={r:r*h0**2,d:d*h0,a:a*h0**wa,c0:c0*h0**wc,x:x*h0**wx,v:v*h0**wv}
    return sp.Poly(exp(f,odd,n).subs(tags),h0).nth(n)


def eq(g,h):
    assert sp.cancel(g-h)==0,(g,h)


def check():
    for f,odd,lead in [
        (f0,1,4*v),(f1,1,15*x/2),(f2,1,3*j*r-15*a*b/2-15*b*d**2),
        (j7,1,-3*j*r/4+3*t*b*r/8+3*b*c0/2),(g,1,0),
        (r10,0,3*t*r/8-15*a/8+3*c0/2-15*d**2/8),
        (b5,1,21*v/8)]:
        for i in (0,1):
            eq(jet(f,odd,i),0)
        eq(jet(f,odd,2),lead)
    eq(jet(b6,0,0),sp.Rational(5,8))
    eq(jet(b3,1,0),5*b/8)
    eq(jet(r9,1,0),0)
    ss={a:2*j*r/(5*b)-2*d**2,c0:(2*j/b-t)*r/4}
    eq(jet(r10,0,2).subs(ss),15*d**2/8)
    for i in range(3):
        eq(jet(f1,1,i,(2,2,3,3)),0)
        eq(jet(f0,1,i,(2,2,3,3)),0)
    eq(jet(f1,1,3,(2,2,3,3)).subs(ss),15*x/2+45*b*d**3)
    eq(jet(f0,1,3,(2,2,3,3)),4*v)
    ss[x]=-6*b*d**3
    for f,n,val in [(f0,4,None),(r11,4,None),(r9,3,35*b*d**3/8)]:
        for i in range(n):
            eq(jet(f,1,i,(2,2,3,4)),0)
        if val is not None:
            eq(jet(f,1,n,(2,2,3,4)).subs(ss),val)
    p4,p7=sp.symbols("p4 p7")
    constant=(12*j**2+180*j*t*b-125*t**2*b**2+320*b**2*p4-80*b*p7)/(640*b)
    eq(jet(r11-3*f0/8,1,4,(2,2,3,4)).subs(ss),constant*r**2-105*b*d**4/8)
    print("C quadratic: four pivots, two N slots and the nonzero quartic obstruction checked.")
    print("Three projected coefficients checked from universal quotient and remainder.")


if __name__=="__main__":
    check()
