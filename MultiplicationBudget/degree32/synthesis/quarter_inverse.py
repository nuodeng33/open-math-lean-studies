"""Rational inverse of the two square-zero jet projections."""
from fractions import Fraction as F
from quarter_jet import add,at,mul,scale,div,forward,mix

def solve2(c,d,b):
    det=c[0]*d[1]-d[0]*c[1]
    return ((b[0]*d[1]-b[1]*d[0])/det,(c[0]*b[1]-c[1]*b[0])/det)

def sub(a,b):return add(a,scale(b,-1))

class Jet:
    def __init__(self,Y,D):
        self.Y0,self.Y1,self.Y2,self.Y3=Y
        self.D=D
        self.Q,self.R=div(self.Y0,D)
        self.b=self.R[2]
        self.N=[div([0]*i+self.Q,D)[1] for i in range(3)]
    def direction(self,Y,m):
        x=Y[7]-2*m
        v=div(Y,self.D)[1]
        rhs=[v[1]-m*self.N[2][1]-self.b*x,v[2]-m*self.N[2][2]]
        n,f=solve2(self.N[1][1:],self.N[0][1:],rhs)
        Dj=[f,n,m]
        Qj,Rj=div(sub(Y,mul(self.Q,Dj)),self.D)
        assert Rj[2]==0 and Rj[1]==self.b*x
        return (x,Dj,Qj,Rj[0])
    def mixed(self,m,n):
        x,D1,Q1,_=self.direction(self.Y1,m)
        y,D2,Q2,_=self.direction(self.Y2,n)
        h=(self.Y3[6]-4*(x*n+y*m)+4*x*y-2*m*n)/3
        sigma=x*n+y*m-2*x*y
        base=sub(self.Y3,add(mul(D1,Q2),mul(D2,Q1),mul(self.Q,[0,h+sigma]),[self.b*h]))
        _,R=div(base,self.D)
        w=R[2]/self.N[0][2]
        Q3,RR=div(sub(base,scale(self.Q,w)),self.D)
        assert RR[2]==0 and Q3[3]==2*h+2*x*n+2*y*m-2*x*y
        return RR[:2],h,w,Q3
    def forms(self):
        f,g,s,t=[self.mixed(m,n)[0] for m,n in ((0,0),(1,0),(0,1),(1,1))]
        return [[a,b-a,c-a,d-c-b+a] for a,b,c,d in zip(f,g,s,t)]
    def quadratic(self):
        (a,b,c,d),(A,B,C,D)=self.forms()
        return [a*C-A*c,b*C+a*D-B*c-A*d,b*D-B*d]
    def recover(self,m):
        a,b,c,d=self.forms()[0]
        n=-(a+b*m)/(c+d*m)
        assert self.mixed(m,n)[0]==[0,0]
        return n
    def chart(self,c,k,m,n):
        C=[k,c,1]
        D=self.D
        a=self.Q[4]-c-D[2]
        U,V=div(sub(self.Q,mul(C,add(D,scale(C,a)))),C)
        assert len(U)==4 and not any(U[2:])
        U=U[:2]
        P=add(D,scale(C,2*a),U)
        R=sub(self.R,scale(C,self.b))
        reg=[k,c,D[0],D[1],D[2],a,*U,*V,self.b,*R[:2]]
        def lift(Y,m):
            x,Dj,Qj,r0=self.direction(Y,m)
            j=at(sub(Qj,add(mul(Dj,C),mul([0,x],P))),3)
            Cj=[j,x]
            rem=sub(Qj,add(mul(Dj,C),mul(Cj,P)))
            u=rem[2]
            final=sub(rem,scale(C,u))
            assert not any(final[2:])
            return [x,j,m,Dj[1],Dj[0],u,final[0],r0-self.b*j],(Cj,Dj,u),final[1]
        A,first,f1=lift(self.Y1,m)
        B,second,f2=lift(self.Y2,n)
        _,h,w,Q3=self.mixed(m,n)
        _,want=mix(C,D,a,P,*first,*second,h,w)
        diff=sub(Q3,want)
        assert diff[3]==0
        return [f1,f2,diff[2],diff[1],diff[0]],reg+A+B+[h,w]
    def cubic(self,m,n):
        def fs(c,k): return self.chart(c,k,m,n)[0][:2]
        x,y=fs(0,0)
        l,v=fs(0,1)
        l-=x;v-=y
        def poly(c):
            x,y=fs(c,0)
            return l*y-v*x
        A,B,C,D=[poly(i) for i in range(4)]
        d=(D-3*C+3*B-A)/6
        c=(C-2*B+A)/2-3*d
        return [A,B-A-c-d,c,d],l,v
    def residual(self,m):
        n=self.recover(m)
        R0=self.chart(0,0,m,n)[0]
        R1=self.chart(1,0,m,n)[0]
        c=R0[2]/(R0[2]-R1[2])
        s=self.chart(c,0,m,n)[0]
        t=self.chart(c,1,m,n)[0]
        k=s[0]/(s[0]-t[0])
        R,pars=self.chart(c,k,m,n)
        assert R[2]==0 and R[0]==0
        return [R[1],R[3],R[4]],pars


def verify():
    from sympy import Poly, symbols
    z=symbols('Z')
    sample=list(map(F,range(1,32)))
    Y=forward(sample)
    data=Jet(Y,[F(i) for i in [3,4,5,1]])
    assert data.N[:2]==[[16,30,25],[-75,-84,-95]]
    assert data.N[1][1]*data.N[0][2]-data.N[0][1]*data.N[1][2]==750
    def mod(v):
        return int(v.numerator)*pow(int(v.denominator),-1,101)%101
    q=data.quadratic()
    assert list(map(mod,q))==[21,0,95]
    m1=F(16);m2=-q[1]/q[2]-m1
    assert m1!=m2
    S=[]
    for i,m in enumerate((m1,m2)):
        n=data.recover(m)
        assert (mod(m),mod(n))==((16,24),(85,78))[i]
        pol,l1,l2=data.cubic(m,n)
        assert mod(l1) and mod(pol[3])
        assert Poly(sum(qi*z**j for j,qi in enumerate(pol)),z).discriminant()>0
        diff,source=data.residual(m)
        if i==0:
            assert pol==[4832,-5152,1592,-112] and (l1,l2)==(44,68)
            assert source==sample and diff==[0,0,0]
        else:
            assert list(map(mod,diff))==[9,99,92]
        d0=data.chart(0,0,m,n)[0][2]
        d1=data.chart(1,0,m,n)[0][2]-d0
        assert (mod(d0),mod(d1))==((68,67),(99,9))[i]
        w=(z-mod(d0))*pow(mod(d1),-1,101)
        S.append(Poly(sum(mod(qi)*w**j for j,qi in enumerate(pol)),z,modulus=101).monic())
    assert [P.all_coeffs() for P in S]==[[1,34,37,0],[1,9,-35,3]]
    assert (S[0]*S[1]).discriminant()%101
    for offset in (3,7,11,17):
        src=[F((i*offset+i*i+1)%23-10,2) for i in range(31)]
        D=[*src[2:5],F(1)]
        obs=Jet(forward(src),D)
        rr,rec=obs.residual(src[15])
        assert not any(rr) and rec==src
    print("2 times 3: six simple real sheets in one horizontal fibre, separated by the mixed second quotient slot.")
    print("All 31 variables recovered at five rational samples; the wrong quadratic root misses all three rows.")


if __name__=='__main__':
    verify()
