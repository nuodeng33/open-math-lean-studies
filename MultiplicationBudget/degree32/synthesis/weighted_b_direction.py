"""Check the leading direction of the two oriented B cubics, with weights 2 and 3."""
from fractions import Fraction as Q
from math import factorial
from bc_common import sample, setup, divide, coef, src


def main():
    _,_,_,_,y,five=sample()
    data=setup(y,five)
    c,L,_,_,m,h,sigma=data
    rm=divide(m,c)[1]
    t6,t5=coef(rm,6),coef(rm,5)
    p,q,f=coef(y,30),coef(y,29),coef(y,27)
    u,v=p-4*c[6],q-4*c[5]
    w=2*L[2]*L[1]-c[3]
    assert 24*w==-8*f+7*p*q+3*p*v+3*q*u+3*u*v
    assert 24*h==8*f-7*p*q+15*u*v
    want=[t6,t5,c[6]*t5+c[5]*t6-2*sigma,u,v,w]
    for sign in (Q(3),Q(-3)):
        table=[src.tail(y,data,sign,sign*i)[0] for i in range(6)]
        got=[]
        for j in range(6):
            order=2 if j<3 else 3
            column=[-row[j] for row in table]
            for _ in range(order):
                column=[b-a for a,b in zip(column,column[1:])]
            assert len(set(column))==1
            got.append(column[0]/factorial(order))
        assert got==want
    print("Both B orientations have common (2,2,2;3,3,3) direction:",want)


if __name__=="__main__":
    main()
