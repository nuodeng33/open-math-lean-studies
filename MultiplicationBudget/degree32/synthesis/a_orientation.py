"""Real Jacobian in the A shifted coordinates and at the degree-56 ray."""
import sympy as sp
from flint import fmpq, fmpq_mat
from a_shift_native import QQ, add, coef, mul, scale, monic, src, square
from a_shift_high import ee, K, u, w
from a_joint_jet import weights


def ordered(t):
    A,B,chi,d,f,t6,t5,t3,a,b,omega,alpha=t[:12]
    C=monic(8,{6:A,5:B,3:chi})
    T=monic(12,{10:d,9:f,7:chi+A*f+B*d-2*A*B,6:t6,5:t5,3:t3})
    e=monic(4,{2:a,1:b})
    M=add(mul(add(T,scale(omega,C)),e),scale(alpha,T))
    M=add(M,[t[19],t[18],t[17],t[16],t[15],t[14],t[13],0,t[12]])
    q,j=t[20:22]
    U=add(scale(q,T),scale(j,C),[0,t[24],t[23],0,t[22]])
    Y=add(square(M),scale(-1,square(U)),scale(t[25],T),scale(t[26],C),
          [t[30],t[29],t[28],0,t[27]])
    return Y,e,U


def compare(args):
    Y,e,U=ordered(args)
    q,j=args[20:22]
    vals=[]
    # Each column has degree <=6, so symmetric differences are exact.
    for i in range(31):
        poly=[]
        for step,weight in [(1,45),(2,-9),(3,1)]:
            top=args[:]
            bot=args[:]
            top[i]+=step
            bot[i]-=step
            poly=add(poly,scale(QQ(weight,60),add(ordered(top)[0],scale(-1,ordered(bot)[0]))))
        vals.append([fmpq(str(coef(poly,j))) for j in range(31)])
    jo=fmpq_mat(vals).det()
    S=list(reversed(src.ssqrt(src.reverse_series(Y,32,17))[:17]))
    R=add(Y,scale(-1,square(S)))
    D=src.divide(S,e)[0]
    Z=src.divide(S,square(e))[0]
    kr=q*q
    V=q*j-kr*args[10]
    ur=V*(args[0]-coef(Z,6))
    wr=V*(args[1]-coef(Z,5))
    coords=[kr,ur,wr,kr*coef(D,8)-q*j,kr*q*coef(U,4),e[1],e[2],
            *S[:15],*(coef(R,i) for i in range(3,16))]
    pt={j:fmpq(str(x)) for j,x in enumerate(coords)}
    assert ur*wr and jo and not any(f.subs(pt) for f in ee)
    mat=fmpq_mat([[f.derivative(i).subs(pt).leading_coefficient() for i in range(7)]
                  for f in ee])
    return mat.det()*fmpq(str(q))/(jo*fmpq(str(kr**12*ur)))


def determinants():
    weights()
    assert sum([29,38,39,41,65,65,67])==344
    assert sum([2,3,3,3,5,5,5])==26
    r,U,W,G,k,a,l,t,z=sp.symbols("rho U W G K a l t z")
    src0=sp.Matrix([k/r**8,k*U/r**14,k*W/r**15,k*l/r**11,k**2*G/r**24,1/t,a])
    j=src0.jacobian([U,W,G,k,a,l,t])
    # r^3=t, so dr/dt=r/(3t).
    j[:,6]+=src0.diff(r)*r/(3*t)
    assert sp.cancel(j.det()+k**5*r**(-72)/t**2)==0
    assert sp.cancel(k**26/r**344*r**78/k**5/(k/r**8)**12/(k*U/r**14)
                     *r**(10+12+13+11)/k-k**7*r**(-110)/U)==0
    assert sp.Matrix([[0,-2,0,0],[0,0,-2,-sp.Rational(1,2)],
                      [-2,0,0,0],[0,0,4,2]]).det()==-8
    pa,pl,da,dl,ba,bl,y=sp.symbols('pa pl da dl ba bl y')
    s=sp.Symbol('s')
    j=sp.Matrix([[pa,pl,0],[da,dl,-2],[ba,bl-4*s,-2*y]])
    assert sp.expand(j.det()-2*(pa*(bl-4*s-y*dl)-pl*(ba-y*da)))==0
    # The numerator of the reciprocal transition equals minus the
    # normal scaling equation, with the four remaining coordinates held fixed.
    d,h=sp.symbols('d h')
    trans=sp.Matrix([z*U,z*W,z*d,h,1/z]).jacobian([U,W,d,h,z])
    assert trans.det()==-z
    assert sp.cancel(2*(z*U)*(z*W)/z-h*z*d-z*(2*U*W-h*d))==0
    print("Weights and augmented determinants, reciprocal transition checked.")


if __name__=="__main__":
    determinants()
    for j in range(1,6):
        point=[QQ((i*i+7*i+j*j+3*i*j)%19-9) for i in range(31)]
        assert compare(point)==-fmpq(1,131072)
    print("Five exact ordered and shifted Jacobian ratios: -1/131072.")
