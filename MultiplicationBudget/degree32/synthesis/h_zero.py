"""Exact Laurent interpolation on the smooth h=0 hyperbola."""
from fractions import Fraction as Q
from math import factorial
from five_bridge import ser_div,ser_sqrt


def evaluate(s,D,E,F,Y23):
    gamma=(7*D*E-8*F)/15
    A=(D+s)/4
    B=(E+gamma/s)/4
    k=(D-3*A)/2
    l=(E-3*B)/2
    chi=(2*F-3*A*E-3*B*D+15*A*B-D*E)/6
    assert chi-A*l-B*k+2*k*l==0
    target=[1,0,D,E,Q(5),F,Q(7),Q(-3),Q(2),Y23]
    C=[1,0,A,B,0,chi,0,0,0,0]
    W=ser_sqrt(ser_div(list(map(Q,target)),list(map(Q,C))))
    T=ser_div(W,C)
    return T[9]+(A-k)*T[7]+(B-l)*T[6]


def main():
    for D,E,F in [(Q(2),Q(5),Q(-7)),(Q(-3),Q(2),Q(11))]:
        gamma=(7*D*E-8*F)/15
        y=Q(17)
        # Degree bound +/-3 follows from the two limiting expansions in the text.
        vals=[Q(i)**3*evaluate(Q(i),D,E,F,y) for i in range(1,10)]
        newton=[]
        while vals:
            newton.append(vals[0])
            vals=[r-l for l,r in zip(vals,vals[1:])]
        assert newton[7:]==[0,0]
        assert newton[6]/factorial(6)==-5*E/(16*4**3)
        # Newton's binomial expansion at s=0 uses binom(-1,j)=(-1)^j.
        constant=sum(v*(-1)**i for i,v in enumerate(newton))
        assert constant==Q(5,2)*(gamma/4)**3
        assert evaluate(Q(3),D,E,F,y+1)-evaluate(Q(3),D,E,F,y)==Q(1,2)
    print("h=0 hyperbola: two cubic poles, generic residual degree six.")


if __name__=="__main__":
    main()
