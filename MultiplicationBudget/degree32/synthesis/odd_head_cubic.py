"""Three exact monic-division certificates at the odd high-coordinate boundary."""
from sympy import symbols, Rational, div


def main():
    t,u,v,A,k,r=symbols("t u v A k r")
    half=Rational(1,2)
    d=t**3+t**2+(u+half)*t+v+3*u
    # The first input changes an even generator by x times this term.
    f1=r*(t/3+Rational(1,6))
    rows=[]
    for endpoint in (False,True):
        f2=-r*r/6
        f3=0
        target2=0
        if endpoint:
            f2+=(A+k)*t**2+A*t+(A-k)/2+u*k
            f3=r*k/3
            target2=(3*A+2*k)*t**7
        q0,_=div(t**8,d,t)
        q1,r1=div(-f1*q0,d,t)
        q2,_=div(target2-f1*q1-f2*q0,d,t)
        _,r3=div(-f1*q2-f2*q1-f3*q0,d,t)
        corrected=r3.expand().coeff(t,2)
        assert (corrected-13*r**3/54).expand()==0
        rows.append((r1.expand().coeff(t,1),r1.expand().coeff(t,2)))
    assert rows[0]==rows[1]
    g9=-(12*u**2+36*u+20*v-3)/12
    g5=-(84*u**2+48*u*v-44*u-8*v+1)/24
    assert (rows[0][0]-r*g5).expand()==(rows[0][1]-r*g9).expand()==0
    # At the outer wall the odd perturbation is a unit, so the full
    # monic reduction is required rather than a Taylor truncation.
    x=symbols("x")
    full=x**12+x**8+r*x**5/3+(u+half)*x**4-r*r*x**2/6+r*x/6+v+3*u
    _,rem=div(x**32,full,x)
    rem=rem.expand()
    assert (rem.coeff(x,11)-13*r**3/54).expand()==0
    assert (rem.coeff(x,9)-r*g9).expand()==0
    assert (rem.coeff(x,5)-r*(g5-r**4/36)).expand()==0
    print("All three eleventh-row cubic obstructions have coefficient 13/54.")
    # Opposite threshold. The strongest head is the even (sixth) slot,
    # so the ninth and fifth rows check the next odd terms directly.
    B,l=symbols("B l")
    d=t**6+t**4+r*t**3/3+(u+half)*t**2+r*t/6+v+3*u+r*r/6
    q0,r0=div(t**16,d,t)
    odd=(B+l)*t**4+B*t**2+l*r*t/3+(B-l)*(half+r*r/6)+u*l
    _,rr=div((3*B+2*l)*t**14-odd*q0,d,t)
    rr=rr.expand()
    L=2*l-B
    assert (rr.coeff(t,5)+13*r**3*(B-l)/54).expand()==0
    r5=(rr.coeff(t,2)-B*r0.expand().coeff(t,4)).expand()
    assert (r5.coeff(v,1)-L+(B-L)*r*r/6).expand()==0
    assert (rr.coeff(t,4).coeff(v,1)-2*L-(B-L)*r*r/6).expand()==0
    assert (r0.expand().coeff(t,3).coeff(v,1)+r*(2*u-Rational(1,3))).expand()==0
    print("Opposite threshold: the eleventh row and its three independent slope checks passed.")
    z=symbols("z")
    d=t**3+t
    q0,_=div(t**8,d,t)
    odd=(B+l)*t*t+l+z
    qeven,_=div(-t*q0,d,t)
    qodd,_=div((3*B+2*l)*t**7-odd*q0,d,t)
    _,cross=div(-l*q0-odd*qeven-t*qodd,d,t)
    assert (cross+6*(z+l)*t).expand()==0
    assert (cross.subs(z,-(2*l-B)/3)+2*(B+l)*t).expand()==0
    print("Wide sixth-slot branch: next odd cross-term forces B+l=0.")


if __name__=="__main__":
    main()
