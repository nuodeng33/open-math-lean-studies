"""J44AY | K-adic compression and genuine simultaneous sections.
Use Python 3, python-flint 0.9.0. No network or external seeds needed.
The finite samples witness nonzero guards and audit formulae. They do not
establish the generic statement by sampling and do not decide density.
"""
import sys
if not __debug__: raise RuntimeError("assertions required")
cross="--cross" in sys.argv
from flint import fmpq as Q, fmpq_mat as Mat, fmpq_poly as Poly
X=Poly([0,1])
def ep(c):
    return c[0]*X**4+c[1]*X**2+c[2]*X
def e0(c):
    return ep(c[:3])+c[3]
def flag(z):
    A,B,c,p,q,f6,f5,f3,i=z[:9]
    H=X**8+A*X**6+B*X**5+c*X**3
    T=X**12+p*X**10+q*X**9+(c+A*q+B*p-2*A*B)*X**7+f6*X**6+f5*X**5+f3*X**3
    K=T+i*H+ep(z[9:12])
    h=c-A*(q-B)-B*(p-A)+2*(p-A)*(q-B)
    return H,T,K,h
def vp(c,H,T):
    return c[0]*T+c[1]*H+ep(c[2:5])
def vec(P):
    return [P[i] for i in range(31)]
def full(c):
    # Tangent chart c[1] = dtheta at 0; r0,s0 on unit circle.
    t,dt,b=c[:3];r=r0-s0*dt;s=s0+r0*dt
    H,T,K,h=flag(c[3:15])
    D=H+e0(c[15:19]);F=K*ep(c[19:22])+vp(c[22:27],H,T)
    R=vp(c[27:32],H,T)+c[32]
    a=1-t*c[19]**2;v=r*(s-b*r)
    Z=a*D*K*T+b*K*D**2+(r*T+s*D)*F+t*F**2+R
    assert Z[31]==0 and Z[32]==1 and Z.degree()==32
    return vec(Z)+[a*t-b*v,a*v+b*t]
def raw(c,key):
    # Ordinary ordered sources in the orientations fixed in the text.
    if key=='A':
        H,T,K,h=flag(c[:12])
        P=c[12]*T+c[13]*H+e0(c[14:18])
        G=K*(X**4+c[18]*X**2+c[19]*X)+vp(c[20:25],H,T)
        Z=G*(G+P)
    else:
        H,T,K,h=flag(c[1:13]);D=H+e0(c[13:17])
        if key=='B':
            P=T+c[0]*H+e0(c[13:17])
            Z=P*(K*(H+ep(c[17:20]))+vp(c[20:25],H,T))
        else:
            P=T+c[0]*H+ep(c[17:20])
            Z=D*(K*P+vp(c[20:25],H,T))
    assert Z[32]==1 and not Z[31] and Z.degree()==32
    return vec(Z+vp(c[25:30],H,T)+c[30])
def jac(fn,c):
    # A single coordinate has polynomial degree <= 6, even on the angle tangent.
    rows=[]
    for k in range(len(c)):
        v=[Q(0)]*len(c)
        for j,w in ((1,45),(2,-9),(3,1)):
            x=c.copy();y=c.copy();x[k]+=j;y[k]-=j
            fx=fn(x);fy=fn(y)
            v=[a+w*(b-d) for a,b,d in zip(v,fx,fy)]
        rows.append([a/60 for a in v])
    return Mat(rows).transpose()

E=(4,2,1,0)
def pr(P):
    return P-P[0]-P[4]*X**4-P[2]*X**2-P[1]*X
def res(P,K):
    return (P%K)[K.degree()-1]
def is8(U):
    return U.degree()<=8 and not U[7]

def toU(W,H):
    return W-W[8]*H
def act(W,H,e):
    def pi(A):
        U=toU(A,H)
        return [U[i] for i in (6,5,3)]
    T=Mat([pi(e*X**i) for i in (4,2,1)]).transpose()
    v=T.solve(Mat([[z] for z in pi(W)]))
    return ep([v[i,0] for i in range(3)])
def aff(W):
    return W-W[0]
def E2(P,L):
    return aff(P-P[4]*L)

def pi(W,H):
    U=toU(W,H)
    return [U[i] for i in (6,5,3)]
def modela(Y,t):
    p,q,j,A,B=t
    S=X**16
    for i in range(14,-1,-1):
        S+=(Y-S*S)[16+i]/2*X**i
    K=X**12+p*X**10+q*X**9+j*X**8
    P=X**4
    for i in (2,1,0):
        P+=(S-K*P)[12+i]*X**i
    for i in (7,6,5,3):
        K+=(S-K*P)[4+i]*X**i
    m,n=P[2],P[1]
    k,l=p-A,q-B
    chi=K[7]-A*l-B*k
    hp=chi-m*B-n*A+2*m*n
    L=X**4+k*X**2+l*X
    h=chi-A*l-B*k+2*k*l
    Qp=L+res(K,L)/h
    H=aff(K//Qp)
    W=S-K*P
    D=K//P
    assert D[3]==K[7]-n*(p-m)-m*(q-n)
    def hP(W):
        return W[3]-m*W[5]-n*W[6]+2*m*n*W[8]
    def calc(s):
        d=hP(W+s*D/2)/hp
        K1=K
        for i in (4,2,1):
            K1+=(S-K1*P-d*H+s*D/2)[4+i]*X**i
        assert not pr(S-K1*P-d*H+s*(K1//P)/2)
        assert aff(K1//Qp)==H
        assert res(Y*Qp,K1**2)==res(Y,K1**2)==0
        Dp=Y//K1**2
        assert Dp==P**2+2*d-s
        W1=(Y//K1)%K1
        assert W1[10]*X**2+W1[9]*X==2*d*E2(P,L)
        return K1,d,res(Y*Qp,K1)
    return calc

def modelbc(Y,t):
    p,q,j,c,f5=t
    A=Y[30]-2*p; B=Y[29]-2*q
    k,l=p-A,q-B
    j7=(Y[27]-2*p*q-2*q*A-2*p*B+A*l+B*k)/3
    chi=j7-A*l-B*k
    h=chi-A*l-B*k+2*k*l
    K=X**12+p*X**10+q*X**9+j*X**8+j7*X**7+f5*X**5
    L=X**4+k*X**2+l*X
    Qp=L+c
    K-=res(K,Qp)*X**3
    dK=X**6+l*X**3
    slope=res(Y*Qp,(K+dK)**2)-res(Y*Qp,K**2)
    K-=res(Y*Qp,K**2)/slope*dK
    assert not res(Y*Qp,K**2) and not res(K,Qp)
    H=aff(K//Qp)
    K0=H*Qp
    lam=res(Y,K0*K0)/h
    J=Y//K0
    D=(J-lam*H**2)//K0
    x=aff(D-H)
    assert not pr(x)
    R=J-K0*D-lam*H**2
    B2=R[10]*X**2+R[9]*X
    C=R-H*B2
    p6,p5,p3=pi(L*x,H)
    sigma=p3-(B-l)*p6-(A-k)*p5
    y6,y5,y3=pi(C-x*(B2-lam*x),H)
    g=(y3-(B-l)*y6-(A-k)*y5)/sigma
    v0=((y6-g*p6)*X**2+(y5-g*p5)*X)/lam
    def calc(tau):
        K=K0+v0+tau*L
        v=K-K0
        assert res(Y,K**2)/h==lam
        assert res(Y*Qp,K**2)==0
        J1=Y//K
        D1=(J1-lam*H**2)//K
        W=J1-K*D1-lam*H**2
        assert D1==D-2*tau and W[11]==0
        B1=W[10]*X**2+W[9]*X
        C1=W-H*B1
        assert B1==B2-2*v0 and C1[7]==0
        assert not pr(toU(C1-C+2*x*v+lam*(v*H**2//K0),H))
        gamma=g-2*tau
        assert not pr(toU(C1-x*(B1-lam*x+gamma*L),H))
        assert res(Y*Qp*L**2,K**3)==res(x*L**2,H)==sigma
        return K,gamma,res(Y*Qp,K)
    return calc,A,B,sigma

slots=(14,13,11,10,9,7,6,5,3)
bank=(14,13,11,7,6,5,3)
def nine(P,K,H):
    R=P-P[12]*K
    R=toU(R,H)
    return sum((R[i]*X**i for i in slots),Poly([]))
def coef(P,powers):
    return [P[i] for i in powers]
def scaled(c):
    return [Q((29*j*j+7*c*c+3*c+5*j*c+1)%107-52,7) for j in range(33)]
def unpack(c,key):
    H,T,K,h=flag(c[:12] if key=='A' else c[1:13])
    Y=Poly(raw(c,key))+X**32
    A,B=H[6],H[5];L=X**4+(K[10]-A)*X**2+(K[9]-B)*X
    t=(K[10],K[9],K[8]);a=res(K,L)/h;H=aff(K//(L+a))
    assert not pr(K-H*(L+a))
    if key=='A':
        return Y,t+(A,B),c[12]**2/4,K
    return Y,t+(a,K[5]),(K-H*(L+a))[4],K
def power(Y,K,A,B):
    L=X**4+(K[10]-A)*X**2+(K[9]-B)*X
    h=res(K,L**2);c=res(K,L)/h
    Qp=L+c;H=aff(K//Qp)
    assert h==res(H**2,K) and not res(K,Qp)
    assert not pr(K-H*Qp) and res(Y*Qp,K*K)==0
    J=Y//K
    lam=res(J,K)/h
    R=J-lam*H**2
    D=R//K
    C=R%K
    B2=C[10]*X**2+C[9]*X
    C-=H*B2
    assert is8(C) and is8(D)
    return H,L,Qp,h,D,lam,B2,C
def solvecol(cols,S,ix):
    C=Mat([coef(U,ix) for U in cols]).transpose()
    assert C.det()
    z=C.solve(Mat([[S[i]] for i in ix]))
    return [z[i,0] for i in range(len(cols))]
def native(Y,K,H,g,sheet,d):
    # Return the raw ordered coordinates, not a product modulo E.
    A,B,chi=H[6],H[5],H[3]
    Hb=X**8+A*X**6+B*X**5+chi*X**3
    j=K[8];T=pr(K-j*Hb)
    flag0=[A,B,chi,K[10],K[9],T[6],T[5],T[3],j]+coef(K,(4,2,1))
    assert flag(flag0)[:3]==(Hb,T,K)
    def V(P,constant=False):
        v=coef(P,(12,8,4,2,1))
        if constant:v+=[P[0]]
        assert P==vp(v,Hb,T)+(P[0] if constant else 0)
        return v
    if sheet=='A':
        M,N,s,P,rho=g
        assert s==rho*rho
        M=M+d[4]
        N=N+d
        G=M-N/rho-M[0]
        U=2*(N/rho+M[0])
        c=flag0+V(U,True)+[P[2],P[1]]+V(G-K*aff(P))
    else:
        Kp,D,xi,eta,lam=g
        if sheet=="C":
            c=[Kp[8]]+flag0+coef(D,E)+coef(Kp,E[:3])+V(eta*K+xi*Kp+d)
        else:
            P=Kp+eta+d[4]/lam
            U=(xi-d[4]/lam)*D+d
            U=aff(U)+D[0]*K
            c=[P[8]]+flag0+coef(P,E)+coef(D,E[:3])+V(U)
    e0=c+[Q(0)]*6
    R=Y-(X**32+Poly(raw(e0,sheet)))
    return c+V(R,True)
def system(Y,t,sheet):
    p,q,j=t[:3]
    if sheet=='A':
        calc=modela(Y,t);A,B=t[3:]
    else:
        calc,A,B,sigma=modelbc(Y,t)
    def make(r):
        K,d,pol=calc(r)
        H,L,Qp,h,D,lam,B2,C=power(Y,K,A,B)
        mu=res(Y,K)/h
        top=lambda W:nine(W,K,H)
        if sheet=='A':
            s=r
            P=X**4+D[6]/2*X**2+D[5]/2*X
            P+=(D-P**2)[4]/2
            x=act(C/2,H,aff(P))
            z=d*(P[0]-Qp[0])-(C/2-P*x)[8]
            probe=s*(d*d-mu)-z*z
            if not s:
                return pol,probe
            M=K*P+d*H+x;N=s*K+z*H
            dc=(Y-M**2+N**2/s)[16]/2
            M+=dc
            Z=Y-M**2+N**2/s
            def move(V):
                return top(2*(V[4]*M-K*V-z/s*H*V)-V**2/s)
            dat=(M,N,s,P)
            def choose(S):
                v=-(S[14]*X**2+S[13]*X)/2
                f=-2*z/s*(P[2]-L[2])
                U=v+aff(P)*(S-move(v))[10]/f
                F=S-move(U)
                assert F[11]==-h*probe/s
                return U,F
        else:
            x=aff(D-H)
            e=B2-lam*x+d*L
            D-=d
            T=K+lam*H+e
            R=Y-D*K*T
            b=R[20]
            xi=(R-b*D*K)[16]/lam
            eta=b-xi
            Z=R-D*(eta*K+xi*T)
            VK=D*(T-K)/lam
            def Bmove(U):
                return top(T*U-U[4]*VK)
            def Bother(U):
                return top(K*U-U[4]*VK)
            def Cmove(U):
                return top(D*U)
            move=Cmove if sheet=='C' else Bmove
            dat=(T,D,xi,eta,lam)
            cols=[f(X**i) for f in (Bmove,Bother,Cmove) for i in (4,2,1)]
            if cross:
                assert Mat([coef(U,slots) for U in cols]).rank()==8
                for ii in range(0,9,3):
                    Bc=cols[:ii]+cols[ii+3:]
                    assert Mat([coef(U,slots) for U in Bc]).rank()==6
                U=ep(solvecol([toU((e-lam*x)*X**i,H) for i in (4,2,1)],toU(x*L,H),(6,5,3)))
                assert Bmove(U)-Bother(U)==Cmove(lam*U+L)
            if sheet=='B':
                U=ep(solvecol(cols[:3],top(Z),(14,13,11)))
                probe=(top(Z)-Bmove(U))[10]
                assert U[4]==lam*xi-mu
                def choose(S):
                    return U,S-Bmove(U)
            else:
                probe=lam*xi-mu
                def choose(S):
                    U=ep(solvecol(cols[6:],S,(10,9,6)))
                    F=S-Cmove(U)
                    assert F[11]-p*F[13]-q*F[14]==-h*probe
                    return U,F
        assert Z.degree()<=14
        S=top(Z)
        assert res(S*Qp,K)==pol
        U,F=choose(S)
        assert res(F*Qp,K)==pol
        def line(u):
            V=ep([Q(u)]+solvecol([move(X**i) for i in (2,1)],S-move(Q(u)*X**4),(10,9)))
            R=S-move(V)
            assert not R[10] and not R[9]
            return R
        return pol,probe,F,K,H,U,dat,line
    return make

def interp(values):
    z=Poly([]);M=Poly([1])
    for i,w in enumerate(values,1):
        z+=M*((w-z(i))/M(i))
        M*=X-i
    return z
def scalar(calc,n=5):
    vals=[calc(Q(i)) for i in range(1,n+1)]
    q=interp([a[0] for a in vals]);R=interp([a[1] for a in vals])
    assert q.degree()==2 and R.degree()<=3
    rem=R%q
    assert rem.degree()==1
    s=-rem[0]/rem[1]
    return s,q,R,rem,vals
def red(v):
    p=65521
    return int(v.p)*pow(int(v.q),-1,p)%p
def normsq(V):
    return sum(V[i]**2 for i in bank)
def gram(S,T):
    return normsq(T)*(normsq(S)-1)-sum(S[i]*T[i] for i in bank)**2
def crossline(calc,t,K,key):
    p,q,j=t[:3]
    def value(i):
        a,b,F,J,H,U,g,line=calc(Q(i))
        S=line(0);n=line(1)-S
        if key!='A':
            assert line(2)==S+2*n and n
            return [gram(S,n)]
        M,N,s,P=g;z=(N-s*J)[8]
        u=s*j+z
        det=(u-s*p*p)*u-s*s*q*(K[7]-p*q)
        assert det
        n2=(line(2)-S-2*n)/2
        assert line(3)==S+3*n+6*n2
        assert n2
        return [(normsq(line(k))-1)*s**2*det**4 for k in range(5)]
    bound=dict(A=16,B=8,C=4)[key]
    vals=[value(i) for i in range(1,bound+4)]
    return [interp(v).degree() for v in zip(*vals)]
def replay():
    for sheet in "ABC":
        for i in range(2,10):
            c=scaled(i)[:31]
            Y,t,s,K=unpack(c,sheet)
            calc=system(Y,t,sheet)
            pole,probe,F,J,H,U,g,line=calc(s)
            assert K==J and not F and not pole and not probe
            A,B=H[6],H[5]
            if sheet=="A":
                g=g+(c[12]/2,)
                M,N,u,P,rho=g
                W=(Y//K)%K
                d=W[10]*W[9]/(W[7]-(K[10]-P[2])*W[9]-(K[9]-P[1])*W[10])
                assert (A,B)==(K[10]-P[2]+W[10]/(2*d),K[9]-P[1]+W[9]/(2*d))
                assert res(Y,K**2)==0 and rho
                other=native(Y,K,H,(M,N,u,P,-rho),sheet,U)
                assert other!=c and raw(other,sheet)==vec(Y)
            else:
                W=Y//K**2
                assert res(Y,K**2) and (W[6],W[5])==(A,B)
                T,D,xi,eta,lam=g
                assert T!=K
                j=T[8]
                assert (j-K[10]**2)*j-K[9]*(K[7]-K[10]*K[9])
                j=K[8]
                assert (j-K[10]**2)*j-K[9]*(K[7]-K[10]*K[9])
                if sheet=='C':
                    other=native(Y,T,H,(K,D,eta,xi,-lam),sheet,U)
                    assert other!=c and raw(other,sheet)==vec(Y)
            assert native(Y,K,H,g,sheet,U)==c
            assert not line(U[4])
            r,Q2,R,rem,vals=scalar(calc)
            assert r==s and Q2(r)==R(r)==0
            assert R.degree()<=(3 if sheet=="A" else 2)
            yy=-Q2[1]/Q2[2]-s
            assert yy!=s and Q2(yy)==0 and R(yy)!=0
            if i==2:
                det=jac(lambda z:raw(z,sheet),c).det()
                assert det
                print(sheet, "i=2; raw det, polar head, residue slope (mod 65521):",
                      *map(red,[det,Q2[2],rem[1]]))
            if cross:
                # Change all seven missing slots, without using another
                # source witness. Every point of the line must commute.
                delta=sum((Q(5+3*m)*X**m for m in bank),Poly([]))
                old=calc(s);other=system(Y+delta,t,sheet)(s)
                for l in (-2,1,3):
                    assert other[7](l)==old[7](l)+delta
                if i==2:
                    degs=crossline(calc,t,K,sheet)
                    bound=dict(A=16,B=8,C=4)[sheet]
                    assert max(degs)<=bound
                    print("  section tests, observed degrees:",degs,"bound:",bound)
        print(sheet,"8 native sources, both directions, second-root exclusion: OK")
    if cross:
        # No source seed: lift arbitrary independently chosen guarded
        # shapes/cross-section parameters back to the six ordered gates.
        Y=X**32+Poly(scaled(17)[:31])
        t=(Q(1),Q(2),Q(-2),Q(3),Q(5))
        for sheet in "ABC":
            calc=system(Y,t,sheet)
            u=Q(4) if sheet=="A" else Q(-2)
            _,_,F,K,H,U,g,line=calc(u)
            if sheet=="A":g=g+(Q(2),)
            for v in (U,ep([2,3,-1]),Poly([])):
                if sheet=="A":
                    M,N,s,P,rho=g
                    W=(M+v[4])**2-(N+v)**2/s
                else:
                    T,D,xi,eta,lam=g
                    W=D*K*T+D*(eta*K+xi*T)
                    W+=D*v if sheet=="C" else T*v-v[4]*D*(T-K)/lam
                Z=Y-nine(Y-W,K,H)
                c=native(Z,K,H,g,sheet,v)
                assert unpack(c,sheet)==(Z,t,u,K)
        print("Independent sections: 9 real lifts, exact unprojected coefficients: OK")
        global r0,s0
        r0=Q(3,5);s0=Q(4,5)
        for i in range(1,20):
            c=scaled(i)
            c[1]=Q(0)
            H,T,K,h=flag(c[3:15])
            assert h
            Y=X**32+Poly(full(c)[:31])
            G,L,Qp,*_=power(Y,K,H[6],H[5])
            assert not res(Y*Qp,K)
        print("AX: both universal polar rows on 19 unrestricted real sources: OK")
if __name__=="__main__":
    replay()
