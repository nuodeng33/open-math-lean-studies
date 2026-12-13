"""MF-25 J10: the normalized three-coordinate escape theorem.
Python 3.11+, python-flint 0.9.0. Requires the adjacent J09 certificate.
"""
import sys,runpy,hashlib
from pathlib import Path
if not __debug__: raise RuntimeError('enable assertions')
src=(Path(sys.argv[sys.argv.index('--j09')+1]) if '--j09' in sys.argv else
     Path(__file__).resolve().parent.parent/'J09'/'verify-j09-convex.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='de50d33e87466a2ad5c4c877ea27aa289e6df20ffe74cbf2f6f7facc0567aebd'
a9=runpy.run_path(str(src))
for name in 'P Q p H S B M1 U chain var'.split():globals()[name]=a9[name]
assert H==-1 and list(S[3:15])==[1,2,1,1,Q(-1,32),1,0,Q(3,8),Q(3,4),Q(1,3),1,0]

def sturm(f,l=0,r=None):
    assert f(l) and (r is None or f(r))
    seq=chain(f,f.derivative())
    def signat(x):
        return var([t.leading_coefficient() if x is None else t(x) for t in seq])
    return signat(l)-signat(r)
def pos(f,deg,l=0,r=None):
    assert f.degree()==deg and f(l)>0 and not sturm(f,l,r),(deg,l,r)

A=p*M1
q1=A.derivative()*B-A*B.derivative()
q2=q1.derivative()*B-2*q1*B.derivative()
q3=q2.derivative()*B-3*q2*B.derivative()
# R=A/B, Z=S14+2 R'', Y=2p^3 (M1/B)''/H, Y'=p^2 Z'/H.
assert (p**3*U).derivative()*B-3*p**3*U*B.derivative()==p**2*q3
assert [q.degree() for q in (q1,q2,q3)]==[14,19,24]
# The lower bound on xi uses a change + to - at a simple root of (p Phi)'.
pos(-p*q2+q1*B-3*B**3,20)
pos(q1+(32-Q(7,2)*p)*B**2,14)
assert sturm(q3,Q(1,10),2)==1
pos(-2*q2-Q(4,3)*B**3,19,0,Q(1,10))
pos(-2*q2-Q(4,3)*B**3,19,2)
pos(2*q2-7*B**3,19,0,6)
pos(q3,24,6)
pos(2*p**3*U+32*H*B**3,21,0,6)
print('Z left <=2 cuts, Z right <=1 cut; Y below -32 has one cut.')
print('Any nu>=3 forces xi>-3; if z<=7 then xi<32.')

# Exact elementary symmetric coefficients of f=h9 for unrestricted slots.
from flint import fmpq_mpoly_ctx
ctx=fmpq_mpoly_ctx.get(tuple('s'+str(j) for j in range(7,15))+
    tuple('r'+str(j) for j in range(7,15))+('w',))
s0=dict(enumerate(ctx.gens()[:8],7))
r0=dict(enumerate(ctx.gens()[8:16],7));r0[15]=ctx.constant(1)
w=ctx.gens()[-1]
hh=[ctx.constant(1)]
for j in range(1,10):
    hh.append((s0.get(16-j,0)-w*r0[16-j]-sum(hh[i]*hh[j-i] for i in range(1,j)))*Q(1,2))
f=hh[-1]
def coef(m):
    return ctx.from_dict({(*i[:-1],0):v for i,v in f.to_dict().items() if i[-1]==m})
lc=Q(-715,65536)
assert coef(9)==lc
e=[coef(9-j)*((-1)**j/lc) for j in range(5)]
s12,s13,s14=(s0[i] for i in [12,13,14])
x,y,z=(r0[i] for i in [11,14,13])
xi=x-Q(3,4)*(s14*z+s13*y-s14**2)-s12
assert e[1]==-Q(48,5)*y
assert e[2]==Q(48,65)*(-13*s14+42*y*y+14*z)
assert e[4]+Q(40,9)*y*e[3]==Q(224,2145)*(120*xi+12*s12-10*s13*y+207*s14**2+
            1560*s14*y**2-450*s14*z-1480*y**4-1680*y*y*z+240*z*z)
# v=-z>=4/3; 0<y^2<17v/50 and 0<y<3v/5.
assert (14+Q(13,100)*Q(3,4))/42<Q(17,50)<Q(9,25)
assert 1680-1480*Q(17,50)>0
assert 11*Q(3,5)+Q(1560,100)*Q(17,50)+Q(450,100)<17
assert Q(17,120)*Q(4,3)-2*Q(4,3)**2 < -3
print('Vieta identity checked. Eight positive roots, y>0 and z<=-4/3 force xi<-3.')

# Check the sign margins of the two odd-part cuts.
assert 360**2<4*100*2*(24+128*Q(4,3))
# At z>=7,y<0: use T-4F/u^3 on the short interval, T+2F/u^3 outside.
assert 768*7-104>5200>96*16+521*4+1
assert 54*4-201>0 and 39*4>Q(1,4)+Q(382,64)
# On -4/3<=z<=7,y<=-32 the two innermost roots have |u|<1/5.
assert -880<24-128*7 and 24+128*Q(4,3)<880 and 128*32>4080
assert 4080-880-101*25-Q(121,125)>0
assert 2*4080>4*880*Q(1,25)+5*121*Q(1,125)
pos(24*p**4+119*p**3-880*p**2+3979,4,1)
assert 768*7-104<5300 and -768*Q(4,3)-104>-5300
assert 219-Q(1,25)-Q(5300,625)-Q(521,3125)-Q(96,15625)>210
assert 210*125>17000>512*32+Q(296,3)
print('F radial branches and odd test at all roots: J6>=-2 (right), J6>=0 (lower strip).')
# 2I_A >= 34-n_m+J6-4nu-2m9.
cases={
 'nu<=2/y<0':(4,-6,1,8),
 'nu<=2/y>0/f<=6':(4,-6,2,6),
 'nu<=2/y>0/f=8':(2,-6,2,8),
 'left/y<0':(2,-2,3,8),
 'left/y>0/nu=4':(2,-2,4,6),
 'right/y<0':(2,-2,3,8),
 'lower strip':(4,0,3,8)}
assert [34-nm+j6-4*nu-2*m9 for nm,j6,nu,m9 in cases.values()]==[4,4,2,2,2,2,2]
assert -3-Q(3,4)*32+Q(1,3)>-27 and 32+Q(3,4)*50+Q(1,3)<70
print('Outside [-27,70] x [-32,50] x [-4/3,7] in (x,y,z): I_A>=1 on common guards.')

if '--cross' in sys.argv:
    import a_index_zero as az
    sy=az.sp
    u=az.x
    s10,s12,s13,s14=[az.names[i] for i in (17,19,20,21)]
    x,z,y,tau=[az.names[i] for i in (30,32,33,34)]
    hh=sy.Symbol('H')
    F0,G0=[sy.fraction(a)[0] for a in (az.F,az.G)]
    assert all(not sy.expand(a-a.subs(tau,1).subs({v:v/tau for v in (x,y,z)})*tau)
               for a in (F0,G0))
    ff=sy.Poly(F0.subs(tau,1),u)
    gg=sy.Poly((G0-s14*u*F0).subs(tau,1),u)
    assert ff.degree()==6 and gg.degree()==8 and all(gg.nth(i)==0 for i in (0,1,3))
    assert gg.nth(8)==5*s13 and gg.nth(7)==40*hh and gg.nth(2)==180*hh**3
    assert sy.diff(ff.nth(4),z)==128*hh
    assert sy.diff(gg.nth(6),z)==-256*hh and sy.diff(gg.nth(4),y)==-512*hh**2
    xi=x-sy.Rational(3,4)*(s14*z+s13*y-s14**2)-s12
    shape=set(az.names[10:22])|{hh}
    for a0 in [ff.nth(4)-128*hh*z,gg.nth(6)+256*hh*z,
               gg.nth(5)-512*hh*xi,gg.nth(4)+512*hh**2*y]:
        assert sy.expand(a0).free_symbols<=shape,sy.expand(a0)
    sub={az.names[i+7]:sy.Rational(str(S[i])) for i in range(15)}
    sub[hh]=-1
    assert not sy.expand(ff.as_expr().subs(sub)-
               (25*u**6+120*u**5+(24-128*z)*u**4-128*y*u**2-100))
    assert not sy.expand((gg.nth(5)-512*hh*xi).subs(sub)+sy.Rational(296,3))
    # The following reductions are on nonzero roots of F, with only powers of u divided.
    t0=(gg.as_expr()-u**5*gg.nth(5))/u**5
    assert not sy.expand((t0+2*ff.as_expr()/u**3).subs(sub)-
               (55*u**3+200*u**2+40*u-768*y/u-380/u**3))
    assert not sy.expand((t0-4*ff.as_expr()/u**3).subs(sub)-
               (-95*u**3-520*u**2+(768*z-104)*u+220/u**3))
    print('Unrestricted source G-S14*u*F and both eliminations checked; C5-512*H*xi is shape-only.')
