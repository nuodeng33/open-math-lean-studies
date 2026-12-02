"""Exact leading equations of the q=0, B=0 finite-octic Y10 boundary."""
from fractions import Fraction as F

from five_bridge import ser_div, ser_sqrt, reversed_coeffs


def convol(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            out[i+j]+=v*w
    return out


def sample():
    A,k,l,chi,s,c2,c1,t,a,lam=map(F,(1,2,3,4,1,2,3,-1,2,3))
    h=chi-A*l+2*k*l
    K=(2*k-A,2*l,2*k*l-chi)
    I=(s-A*A,chi,c1-A*chi)
    T=[(i-(a**3*v+3*a*a*j)/(2*lam))/a for i,v,j in zip(I,K,(1,0,l))]
    z=(l+a*a*T[1])/(2*lam)
    w=-z/(h*lam)
    C=[t,c1,c2,chi,s,0,A,0,F(1)]
    W=convol(C,[F(2),l,k,0,F(1)])
    for i,v in zip((6,5,3),T):
        W[i]+=v
    Wrev=list(reversed(W))+[F(0),-w,0,F(3),l*w]
    target=list(reversed((convol(list(reversed(C)),convol(Wrev,Wrev))+[0]*33)[:33]))
    return target,[A,s,c2,c1,t,a,lam,z,w]


def rows(target,variables):
    A,s,c2,c1,t,a,lam,z,w=variables
    d10=(target[30]-A)/2
    l=target[29]/2
    k=d10-A
    chi=(target[27]-4*A*l-2*d10*l)/3
    h=chi-A*l+2*k*l
    C=[t,c1,c2,chi,s,0,A,0,F(1)]
    cr=reversed_coeffs(C,8)
    W=ser_sqrt(ser_div(reversed_coeffs(target,32),cr))
    tau=ser_div(W,cr)
    T=(tau[6],tau[7],tau[9]+A*tau[7])
    K=(2*k-A,2*l,2*k*l-chi)
    I=(s-A*A,chi,c1-A*chi)
    out=[W[13],W[14]+w,W[15],W[17]-l*w,
         2*lam*z-l-a*a*T[1],-2*h*lam*w-2*z]
    return out+[2*lam*(i-a*v)-a**3*b-3*a*a*j for i,v,b,j in zip(I,T,K,(1,0,l))]


def det_mod(m,p):
    det=1
    for i in range(len(m)):
        k=next((k for k in range(i,len(m)) if m[k][i]%p),None)
        if k is None:
            return 0
        if k!=i:
            m[i],m[k]=m[k],m[i]
            det=-det
        v=m[i][i]%p
        det=det*v%p
        for j in range(i+1,len(m)):
            r=m[j][i]*pow(v,-1,p)%p
            m[j]=[(x-r*y)%p for x,y in zip(m[j],m[i])]
    return det


def remaining_map(target,point,d):
    """Use the high three vector rows without solving at any other target."""
    A,_,_,_,_,a,*_=point
    l=target[29]/2
    k=(target[30]-3*A)/2
    chi=(target[27]-(target[30]+3*A)*l)/3
    t5=chi/a-2*l*a*a*d
    def at_s(s):
        t6=(s-A*A)/a-d*(a*a*(2*k-A)+3*a)
        def compute(c2,c1):
            cr=reversed_coeffs([0,c1,c2,chi,s,0,A,0,1],8)
            W=ser_sqrt(ser_div(reversed_coeffs(target,32),cr))
            rad=ser_div(W,cr)
            return rad[6],rad[7],rad[9]+A*rad[7],W[13],W[15]
        b6,b5,*_=compute(0,0)
        c1=2*(b5-t5)/3
        c2=2*(b6-t6)/3
        T6,T5,t3,wm1,wm3=compute(c2,c1)
        assert (T6,T5)==(t6,t5)
        return a*t3-(c1-A*chi)+d*(a**3*(2*k*l-chi)+3*a*a*l),t6,wm1,wm3
    f0=at_s(F(0))[0]
    slope=at_s(F(1))[0]-f0
    assert slope==3*a*(chi-A*l+2*k*l)/2+2*l
    s=-f0/slope
    f,t6,w1,_=at_s(s)
    assert not f
    return target[19]-2*w1,t6,t5


def main():
    target,point=sample()
    assert rows(target,point)==[0]*9
    p=101
    columns=[]
    for j in range(9):
        v=point[:]
        v[j]+=p
        diff=[F(d,p) for d in rows(target,v)]
        columns.append([x.numerator*pow(x.denominator,-1,p)%p for x in diff])
    det=det_mod(columns,p)
    assert det==56
    print("Nine leading rows vanish; Jacobian determinant mod 101 =",det)
    p0,t60,t50=remaining_map(target,point,F(0))
    p1,t61,t51=remaining_map(target,point,F(1))
    p2,_,_=remaining_map(target,point,F(2))
    lc=(p2-2*p1+p0)/2
    minor=t61*t50-t60*t51
    assert lc and minor
    print("Y19 quadratic leading coefficient and fractional-linear guard:",lc,minor)


if __name__=='__main__':
    main()
