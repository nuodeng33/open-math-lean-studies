"""C vertical Y5. Exclude every strict quadratic head at infinite constant.
Reuse the actual quotient, weighted coefficients and labels of c_fifth_tie.
"""
from c_fifth_tie import *
def F(u):return u[2]-l*u[0]-k*u[1]
P,Q,Q2=map(F,[ps0,ps1,ps2])
def wjet(f,e,ww,cap,mask=None):
 # Use b,H units. For positive weights ordinary-degree precision cap//min
 m=cap//min(ww[:2]+ww[3:5])
 h=jet(f,e,m).subs({v:b*v,x:b*x,r:r*b/H})/(b**odd(f))
 p=sp.Poly(h.subs({z0:q**wi*z0 for z0,wi in zip((a,x,v,r,s,d),ww)}),q)
 return [sp.factor(p.nth(i).subs(mask or {})) for i in range(cap+1)]
ww=(2,3,1,2,1,1)

# The odd coordinate in this script is always divided by t^3*b.
assert F(ps3)==2*g
assert P.degrees()[5]==2 and Q.degrees()[5]==1 and not Q2.degrees()[5]

def order_one():
    # Used even if v or x has a pole. At the top c degree the raw
    # linear coefficient occurs at most once, for the rows below.
    fs=[(qs[0],2),(qs[1],3),(qs[2],3),(P,2),(Q,1),(Q2,0),(g,0),(h,0)]
    for f,e in fs:
        assert max(m[4] for m in f.monoms() if m[5]==e)<=1
    # Allow v unbounded, x/v small. Check the linear terms with d=0,
    # retaining products with v; all higher monomials obey the bound
    # justified in the proof.
    def cut(f,e):
        return sp.cancel(jet(f,e,1).subs({v:b*v,x:b*x,r:r*b/H,d:0})/(b**odd(f)))
    verify([cut(f,e) for f,e in fs],[
        12*(a*v+x),6*(a*v-x),3*(r-24*s*v)/4,
        -3*(r-24*s*v)/8,-(r-12*s*v)/4,r/8,0,-r/2])
    # For the first projection the leading c^2 coefficient is exact.
    assert ps0[0].derivative(5).derivative(5)==6*(A-T/4)
    assert not ps1[0].degrees()[5]
    for f,e,z0 in [(J2,0,-sp.Rational(5,4)),(J1,0,-5*v/4),
                   (n2,1,-sp.Rational(3,4)),(n1,1,-3*v/4),(t6,0,-sp.Rational(3,2)),
                   (r11,0,3*v/2),(jred,1,0)]:
        verify([cut(f,e).subs({r:0,x:0,a:0,s:0})],[z0])
    print("Large linear perturbation and common odd factor checked.")


flead=2*(-5*Z/4-sp.Rational(3,4))*(-5*Z*v/4+3*(1-4*v)/16)-Z*(-3*(r-24*v)/8-Z*(r-12*v)/4+Z**2*r/8)

e0=(24*a*v-12*a-3*d*r+48*d*v-4*d-3*r+8*v+24*x)/2
e1=-3*(-8*a*v-12*a-12*d-3*r+16*v+8*x-2)/4
e2=r-24*v+4
e3=Z*r-3*v
e4=-(12*a-48*d*v+8*d+3*r-16*v)/8+3*Z*d*r/4
es=flead+7*Z/8
e6=M*(Z-3)/2-Z*((24*a+48*d+5)/8+Z**2*a)
e5=M*((Z-3)*v/2+sp.Rational(3,8))-Z*(3*(-8*a+16*d*v-4*d-2*r+7*v+8*x)/8-Z*r/4+Z**2*x)

def scaled():
    def ck(f,e,n,want,wt=ww):
        vals=wjet(f,e,wt,n)
        verify(vals,[0]*n+[want])
    wt=(1,2,1,2,1,0)
    for f,e,want in [(P,2,-(3*r+7*s**2-72*s*v)/8),
                     (Q,1,-(r-12*s*v)/4),(Q2,0,r/8)]:
        ck(f,e,2,want,wt)
    ck(qs[0],2,3,(24*a*v-12*a*s-3*d*r+48*d*s*v-4*d*s**2-3*r*s+8*s**2*v+24*x)/2)
    ck(qs[1],3,3,-3*(-8*a*v-12*a*s-12*d*s**2-3*r*s+16*s**2*v+8*x-2*s**3)/4)
    ck(qs[2],3,2,3*(r-24*s*v+4*s**2)/4)
    ck(jred,1,2,-(12*a-48*d*v+8*d*s+3*r-16*s*v)/8)
    ck(g,0,3,-3*d*r/4)
    ck(ps0[0],2,2,(24*a+48*d*s+5*s**2)/8)
    ck(ps0[1],2,3,3*(-8*a*s+16*d*s*v-4*d*s**2-2*r*s+7*s**2*v+8*x)/8)
    ck(ps1[0],0,1,0)
    ck(ps1[1],0,2,-r/4)
    check6=wjet(g-3*D*h/2,0,ww,6)
    verify(check6[:6],[0]*6)
    verify([check6[6].subs(r,0)],[-5*a**3/4])
    print("Scalar projection, weighted rows and exceptional sixth order checked.")


def finish_escape():
    verify([es.subs({Z:3*v/(24*v-4),r:24*v-4})],
           [3*(2586*v**3-1362*v**2+227*v-12)/(128*(6*v-1)**2)])
    unit([2586*v**3-1362*v**2+227*v-12,66*v**2+19*v+7],(v,))
    unit([e0,e1,e2,e3,e4,es,e6,e5],(M,Z,r,a,x,d,v))
    print("Cubic coprimality and last rational unit ideal checked.")


if __name__=="__main__":
    order_one()
    scaled()
    finish_escape()
