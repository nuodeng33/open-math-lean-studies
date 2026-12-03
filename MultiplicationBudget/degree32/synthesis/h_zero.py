"""Exact Laurent interpolation on the smooth h=0 hyperbola."""
from fractions import Fraction as Q
from math import factorial
from five_bridge import ser_div,ser_sqrt,reversed_coeffs
from bc_common import add,coef,divide,mul,scale,src
from tail_signs import data,det_at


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


def actual_simple_pole():
    G=list(map(Q,[-4,3,-3,0,1]))
    L=list(map(Q,[2,-2,-4,0,1]))
    C=list(map(Q,[-10,11,8,-6,10,1,-7,0,1]))
    assert len(add(C,scale(-1,mul(G,L))))<=3
    q=Q(2)
    u4,u2,u1,mu,delta=map(Q,[-1,-2,-2,-4,-4])
    U=add(scale(q,C),[0,u1,u2,0,u4])
    f=add(scale(1/q,mul(C,U)),scale(mu,C))
    theta=-coef(divide(f,G)[1],3)/coef(divide(src.mono(10),G)[1],3)
    assert theta==Q(-29,210)
    quotient,rem=divide(add(f,src.mono(10,theta)),G)
    D=add(quotient,[delta])
    M=add(D,scale(-1,U))
    fixes=add(rem,scale(-delta,G))
    point=[coef(C,i) for i in (6,5,4,3,2,1,0)]
    point += [coef(M,i) for i in (10,9,8,6,5,4,3,2,1,0)]
    point += [q,u4,u2,u1]
    assert data(point)[1]==M
    point += [1/theta,G[2]/theta,G[1]/theta,G[0]/theta,
              -1/(q*theta),-mu/theta]+[coef(fixes,i)/theta for i in (4,2,1,0)]
    def boundary_map(v):
        c,m,u=data(v)
        s4,s2,s1,s0,d,bb,r4,r2,r1,r0=v[21:]
        head=mul(c,add(mul(m,m),scale(-1,mul(u,u))))
        tail=add(mul([s0,s1,s2,0,s4],add(m,u)),scale(d,mul(c,u)),
                 scale(bb,c),[r0,r1,r2,0,r4])
        return [coef(head,i) if i>=17 or i==15 else coef(tail,i) for i in range(31)]
    out=boundary_map(point)
    assert all(out[i]==int(i==10) for i in range(17) if i!=15)
    p2=101**2
    lifted=[Q(x).numerator*pow(Q(x).denominator,-1,p2)%p2 for x in point]
    assert det_at(lifted,boundary_map)==89
    print("h=0, unit q, actual simple-pole chart: theta=-29/210, Jacobian mod 101 = 89")
    quotient_direction(C,M,U,G,L)


def quotient_direction(C,M,U,G,L):
    Y=mul(C,add(mul(M,M),scale(-1,mul(U,U))))
    cstar=C[:]
    cstar[0]=0
    cr=reversed_coeffs(cstar,8)
    W=ser_sqrt(ser_div(reversed_coeffs(Y,32),cr))
    tau=ser_div(W,cr)
    H=ser_div([sum(cr[i]*cr[j-i] for i in range(j+1)) for j in range(18)],W)
    A,B,k,l=C[6],C[5],L[2],L[1]
    T6,T5=tau[6],tau[7]
    sig=-(tau[9]+l*T6+k*T5)/2
    n=tau[9]+(A-k)*T5+(B-l)*T6
    assert (sig,n)==(Q(73,35),Q(29,210))
    def leading(q):
        D=add(W[:13][::-1],scale(q*q/2,H[:5][::-1]),scale(q,cstar))
        _,j=divide(divide(Y,D)[0],D)
        eta2=-W[14]-q*q*H[6]/2
        eta1=-W[15]-q*q*H[7]/2
        phi=W[17]+q*q*H[9]/2-l*eta2-k*eta1
        t=-phi/sig
        return [q*coef(j,9)-2*eta1-t*T5,
                q*(coef(j,7)-A*coef(j,9))-2*B*eta2-B*t*T6]
    f0,fp,fm=[leading(Q(q)) for q in (0,1,-1)]
    a2=[(p+m)/2-z for z,p,m in zip(f0,fp,fm)]
    a3=[(p-m)/2 for p,m in zip(fp,fm)]
    det=a2[0]*a3[1]-a2[1]*a3[0]
    for q in map(Q,[-4,-2,2,3,5]):
        assert leading(q)==[z+q*q*b+q**3*c for z,b,c in zip(f0,a2,a3)]
    assert leading(Q(2))==[0,0] and det
    print("q^2,q^3 pivot on the simple-pole component:",det)
    residues,values=simple_three(Y,A,T6,T5)
    assert residues==[0,0,0] and values[:2]==(Q(2),C[0])
    # The same octic head after an independent high perturbation no longer
    # solves all three equations.
    bad=Y[:];bad[15]+=1
    assert any(simple_three(bad,A,T6,T5)[0])
    print("Three-variable simple-pole inverse: all residuals vanish and a high perturbation is detected")


def simple_three(Y,A,T6,T5):
    """Generic h=0, unit n,q, finite-t chart, in A,T6,T5 only."""
    X,E,F=Y[30],Y[29],Y[27]
    B=(E+(7*X*E-8*F)/(15*(4*A-X)))/4
    k,l=(X-3*A)/2,(E-3*B)/2
    chi=A*l+B*k-2*k*l
    def at(s,c2,c1):
        C=[0,c1,c2,chi,s,B,A,0,1]
        cr=reversed_coeffs(C,8)
        W=ser_sqrt(ser_div(reversed_coeffs(Y,32),cr))
        tau=ser_div(W,cr)
        H=ser_div([sum(cr[i]*cr[j-i] for i in range(j+1)) for j in range(18)],W)
        return C,W,tau,H
    _,_,rad,_=at(0,0,0)
    n=rad[9]+(A-k)*rad[7]+(B-l)*rad[6]
    def shape(s):
        _,_,rad,_=at(s,0,0)
        return at(s,2*(rad[6]-T6)/3,2*(rad[7]-T5)/3)
    s=2*shape(Q(0))[1][13]/n
    C,W,rad,H=shape(s)
    assert W[13]==0 and H[5]==0
    sig=-(rad[9]+l*T6+k*T5)/2
    def digits(q):
        eta2=-W[14]-q*q*H[6]/2
        eta1=-W[15]-q*q*H[7]/2
        t=-(W[17]+q*q*H[9]/2-l*eta2-k*eta1)/sig
        d0=add(W[:13][::-1],scale(q,C),scale(q*q/2,H[:5][::-1]))
        V,J=divide(divide(Y,d0)[0],d0)
        return t,V,J,[q*coef(J,9)-2*eta1-t*T5,
                      q*(coef(J,7)-A*coef(J,9))-2*B*eta2-B*t*T6]
    v0,vp,vm=[digits(Q(q))[-1] for q in (0,1,-1)]
    a2=[(p+m)/2-z for z,p,m in zip(v0,vp,vm)]
    a3=[(p-m)/2 for p,m in zip(vp,vm)]
    d=a2[0]*a3[1]-a2[1]*a3[0]
    q2=(-v0[0]*a3[1]+v0[1]*a3[0])/d
    q3=(-a2[0]*v0[1]+a2[1]*v0[0])/d
    q=q3/q2
    t,V,J,_=digits(q)
    z=coef(J,9)/2
    y=(coef(J,7)-A*coef(J,9))/(2*B)
    # Low vector remaining after the c coefficient is projected modulo W8.
    low=add(scale(-1,J),scale(2,mul([0,z,y],V)))
    F3=[coef(low,i)-coef(low,8)*coef(V,i) for i in (6,5,3)]
    u=(F3[2]-k*F3[1]-l*F3[0])/(2*n)
    return [q3*q3-q2**3,F3[0]-2*u*T6,F3[1]-2*u*T5],(q,t,u,y,z)


def rational_triple_pole():
    D,E,F=map(Q,(2,5,-7))
    Y=[Q((7*j+3)%17-8) for j in range(33)]
    Y[32],Y[31],Y[30],Y[29],Y[27]=1,0,D,E,F
    A=2*(F+D*E)/(15*E)
    k,l=(D-3*A)/2,E/2
    chi=l*(A-2*k)
    def series(s,c2,c1):
        C=[0,c1,c2,chi,s,0,A,0,1]
        cr=reversed_coeffs(C,8)
        W=ser_sqrt(ser_div(reversed_coeffs(Y,32),cr))
        T=ser_div(W,cr)
        H=ser_div([sum(cr[i]*cr[j-i] for i in range(j+1)) for j in range(18)],W)
        return C,W,T,H
    _,_,T,_=series(0,0,0)
    n=T[9]+(A-k)*T[7]-l*T[6]
    T6=-n/(2*l)
    def shape(s):
        _,_,b,_=series(s,0,0)
        return series(s,2*(b[6]-T6)/3,2*b[7]/3)
    s=2*shape(0)[1][13]/n
    C,W,T,H=shape(s)
    assert W[13]==T[7]==T[9]+k*T[7]+l*T[6]==0 and T[6]==T6
    f1=C[1]+l*s
    c10=f1+l*A*A-(A+k)*chi
    a=3*chi/(f1-l*A*A-3*k*chi)
    lam=l*a**3/chi
    q=(a*n-c10+2*l*s)/(4*l)
    assert q and a and lam and n
    base=add(W[:13][::-1],scale(q,C),scale(q*q/2,H[:5][::-1]))
    Q1,rem=divide(Y,base);V,J=divide(Q1,base)
    M,L=divide(base,V)
    assert coef(J,11)==0 and coef(L,5)==0 and coef(L,6)==T6
    z=(coef(J,9)+l/lam)/2
    varP=add(scale(a,M),[0,0,1])
    rem11=coef(divide(mul(varP,J),base)[1],11)
    angular_h=(rem11-2*z)/(2*q*lam)
    angular_b=(A*l+lam*coef(J,7)-2*lam*A*z)/(2*lam)
    e2=-W[14]-q*q*H[6]/2;e1=-W[15]-q*q*H[7]/2
    phi=W[17]+q*q*H[9]/2-l*e2-k*e1
    angular_t5=(q*z-e1)*T6/q
    angular_sig=-phi*T6/(2*q)
    assert phi+2*q/T6*angular_sig==0
    assert q*z==e1+q/T6*angular_t5
    assert -2*q*angular_h*lam==2*z-rem11
    assert 2*lam*z-l-lam*coef(J,9)==0
    assert 2*lam*(angular_b+A*z)-A*l-lam*coef(J,7)==0
    Tlow=(T6,0,-l*T6)
    K=(2*k-A,2*l,2*k*l-chi)
    I=(V[4]-A*A,chi,V[1]-A*chi)
    assert all(2*lam*(i-a*t)==a**3*kk+3*a*a*j
               for i,t,kk,j in zip(I,Tlow,K,(1,0,l)))
    # Vary only the independent Y19: the resulting forced q is affine,
    # with slope 1/(2*n); the high values a, lambda remain fixed.
    s_new=s+1/n
    assert (a*n-c10+2*l*s_new)/(4*l)-q==1/(2*n)
    print("h=0, unit q, C0 with pole: triangular rational e=3, f=1 leading system verified")
    return angular_h,s,q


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
    actual_simple_pole()
    rational_triple_pole()


if __name__=="__main__":
    main()
