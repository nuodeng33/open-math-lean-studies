"""Exclude the D/U tie at an infinite physical constant for a vertical Y5 wall.
Exact weighted rows, projection coefficients and small ideal tests over Q.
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

from c_mixed_vertical import one,c
a,d,v,x,b,c0,r,s=sp.symbols("a d v x b c r s")
t,j=sp.symbols('T J')
H=sp.symbols('H')
# Variable B is t^3*(b+x), linear slot is t^3*(b*d/2+v) before scale().
# Set A=t^2*T/4+a, Y=4*t^3*b, J=t^5*(T*b-H)/2.
def jet(f,nn=0,n=1):
 ss=0
 for mm,cf in f.to_dict().items():
  A0,B0,D0,U0,V0,C0,T0,Y0,J0,P4,*pi=mm
  assert U0>=V0 and nn>=C0
  rr=T0+J0+2*P4+sum((i//2 if i%2==0 else (i-3)//2)*e for i,e in enumerate(pi,6))
  ii=B0+V0+Y0+J0+sum(pi[1::2])
  rr+=(ii//2)*3
  pw=nn-C0
  if pw+rr+A0>n:continue
  ss+=sp.Rational(str(cf))*(a+r*t/4)**A0*(b+x)**B0*d**D0*(v+b*d/2)**V0*s**pw*t**T0*(4*b)**Y0*((t*b-H)/2)**J0*sp.Symbol('p4')**P4*sp.prod(sp.Symbol('p'+str(i))**jj for i,jj in enumerate(pi,6) if jj)*r**rr
 ss=sp.expand(ss)
 return sp.expand(sum(o for o in sp.Add.make_args(ss) if sum(o.as_powers_dict()[z] for z in (r,a,x,s))<=n))

# scaled coefficients R,N have powers of c; compute using actual C.
r6,r5,r3,r8=map(diff,(6,5,3,8))
Z,M=sp.symbols("Z M")
# P as reversed
d0=tc[4]-A*k-D
pc=[one,zero,A-k,B-l,D-d0-k*(A-k)]
def conv(f,g,i):
 return sum((f[k]*g[i-k] for k in range(max(0,i-len(g)+1),min(i,len(f)-1)+1)),zero)
def pre(j):
 return conv(tc,pc,16-j)-conv(C,C,16-j)
J2,J1=[pre(i)/2 for i in (10,9)]
P2=[conv(pc,pc,8-i) for i in (6,5,3)]
sX=[A,B,chi]
n2,n1=-r10/2,-r9/2
def cn(i,i2,i1):return C[10-i]*i2+C[9-i]*i1
ps0=[-rf+ss*r8-2*(cn(i,n2,n1)-ss*cn(8,n2,n1)) for i,ss,rf in zip((6,5,3),sX,(r6,r5,r3))]
ps1=[pre(i)-ss*pre(8)-2*(cn(i,J2,J1)-ss*cn(8,J2,J1)) for i,ss in zip((6,5,3),sX)]
ps2=[(f-ss)/4 for f,ss in zip(P2,sX)]
ps3=[2*f for f in (t6,t5,t3)]

jred=c*j7+qs[0]/2
assert jred.degrees()[5]<=1
q=sp.Symbol("q")
def odd(f):
 parity={(mm[1]+mm[4]+mm[7]+mm[8]+sum(mm[11::2]))%2 for mm in f.monoms()}
 assert len(parity)==1
 return parity.pop()

def scale(f,e,n,ws=(1,2,1,2,1)):
 # Normalize odd equations by the raw unit b=Y29/4 and set r=t^2*H/b.
 w=jet(f,e,n).subs({v:b*v,x:b*x,r:r*b/H})/(b**odd(f))
 return sp.Poly(w.subs({a0:w0*q**k for a0,w0,k in zip((a,x,v,r,s),(a,x,v,r,s),ws)}),q)
def lead(f,e,n,ws=(1,2,1,2,1)):
 po=scale(f,e,n,ws)
 assert all(sp.cancel(po.nth(j))==0 for j in range(n)),po
 return sp.factor(po.nth(n))

def verify(actual,expected):
    assert len(actual)==len(expected)
    for lhs,rhs in zip(actual,expected):
        assert sp.cancel(lhs-rhs)==0,(lhs,rhs)


def heads():
    assert all(not (jet(f,e,0)) for f,e in zip(qs[:3],[2,3,3]))
    for f in [g,h]:
        assert not (jet(f,f.degrees()[5],0))
    rows=[(qs[0],2),(qs[1],3),(qs[2],3),(jred,1),(r11,0),(h,0),(g,0)]
    w=(1,2,1,2,1)
    u=(1,3,2,4,2)
    verify([lead(f,e,n,w) for (f,e),n in zip(rows,(2,2,2,1,1,2,2))],[
        -6*a*s+12*a*v-3*d*r/2-2*d*s**2+24*d*s*v+12*x,
        9*a*s+6*a*v+9*d*s**2-6*x,3*(r+4*s**2-24*s*v)/4,
        -(3*a+2*d*s-12*d*v)/2,3*v/2,-r/2,-3*d*r/4])
    verify([lead(f,e,n,u) for (f,e),n in zip(rows,(3,3,4,1,2,4,3))],[
        5*a**3-6*a*s+12*a*v+12*x,3*(5*a**3+12*a*s+8*a*v-8*x)/4,
        -(5*a**4+108*a**2*s+72*a**2*v+48*a*x-6*r-24*s**2+144*s*v)/8,
        -3*a/2,3*(5*a**2+8*v)/16,(20*a*x-r)/2,-5*a**3/4])
    print("Two supporting weights and the exact reduced seventh row checked.")


def projection():
    rows=[(J2,0),(J1,0),(n2,1),(n1,1),
          (ps0[0],2),(ps0[1],2),(ps1[0],0),(ps1[1],0),
          (ps2[0],0),(ps2[1],0),(ps3[0],0),(ps3[1],0)]
    w=(1,2,1,2,1)
    u=(1,3,2,4,2)
    for ws,n,expect in [
        (w,1,[-sp.Rational(5,4),-5*v/4,-sp.Rational(3,4),3*(s-4*v)/16,
              3*(a+2*d*s),3*(-2*a*s-d*s**2+4*d*s*v+2*x)/2,
              0,0,a,x,-3,-3*v]),
        (u,2,[-sp.Rational(5,4),-5*(8*v-3*a**2)/32,-sp.Rational(3,4),
              3*(2*s-8*v-5*a**2)/32,3*a,3*(x-a*s),0,0,a,x,-3,-3*(8*v+5*a**2)/8])]:
        verify([lead(f,e,j,ws) for (f,e),j in zip(rows,(0,n,0,n,1,n+1,0,n-1,1,n+1,0,n))],expect)
    print("Both projection slots verified on the two weights.")

def unit(fs,vs):
    assert list(sp.groebner([sp.expand(f) for f in fs],*vs,domain=sp.QQ))==[1]


def finish():
    # First weight. Set s=1 in initial coordinates and divide a,x by d.
    sys=[6*a+12*a*v+11-6*v,10*a+16*a*v+16-19*v,
         x-a*v-3*(a+1)/2,Z*(24*v-4)-3*v]
    verify([sp.resultant(sys[0],sys[1],a)],[-2*(7+19*v+66*v**2)])
    j2,j1=-sp.Rational(5,4),-5*v/4
    m2,m1=-sp.Rational(3,4),3*(1-4*v)/16
    q6=2*M*(Z*j2+m2)-Z*(3*(a+2)+Z**2*a-3*M)
    q5=2*M*(Z*j1+m1)-Z*(3*(-2*a-1+4*v+2*x)/2+Z**2*x-3*M*v)
    big6=2*(Z*j2+m2)+3*Z-4*a*M
    big5=2*(Z*j1+m1)+3*Z*v-4*x*M
    for eq in [(q6,q5),(big6,big5)]:
        unit(sys+list(eq),(M,Z,a,x,v))
    # Second weight, a=1, Z means physical Z times reciprocal constant.
    sub={x:s+sp.Rational(5,48),v:-s/2-sp.Rational(25,48),Z:6*s/5}
    j1=-5*(8*v-3)/32
    m1=3*(2*s-8*v-5)/32
    p6=s*(-4*M**2+2*M*(Z*j2+m2))-Z*(3+Z**2-3*M*s)
    p5=s*(-4*x*M**2+2*M*(Z*j1+m1))-Z*(3*(-s+x)+Z**2*x-3*M*s*(8*v+5)/8)
    unit([p6.subs(sub),p5.subs(sub),1536*s**2+1080*s+665],(M,s))
    print("Three exact final unit ideals verified.")


if __name__=="__main__":
    heads()
    projection()
    finish()
