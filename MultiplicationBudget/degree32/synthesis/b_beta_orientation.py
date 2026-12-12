"""Escape of the B octic constant. Exact Jacobian and conormal recovery."""
from fractions import Fraction as Q
from flint import nmod_poly
from tail_signs import src,add,scale,coef,mul
from c_wall_duals import reduced,candidate
from c_norm_filter import conormal_test
from ac_flag_signs import sextic,test_prime

SAMPLE=[-4,2,3,-1,1,3,-2,-3,3,3,0,-4,-2,-1,-1,-3,5,0,1,2,0,2,-4,-1,2,-3,-4,5,2,1,0]


def out(t,read=False):
    A,B,C,H,D,J,E,k,l,M,I,N,O,F0,a=t[:15]
    d,e=t[15:17]
    p8,p6,p5,p4,p3,p2,p1,p0=t[17:25]
    r8,r4,r2,r1,r0=t[25:30]
    z=t[30]
    h=H-A*l-B*k+2*k*l
    F=z*p6; G=z*p5; G3=z*p3+a*h
    W=[M,l,k,0,1]
    V=[E,J,D,H,C,B,A,0,1]
    L=[F0,O,N,G3,I,G,F]
    T=add(mul(W,V),L)
    p11=a*h
    p10=d-a*F
    p9=e+a*(A*h-G)
    p7=a*(C*h-G3-(A-k)*G-(B-l)*F)+B*d+A*e
    U=[0,B-l,A-k,0,1]
    G4=add(V,scale(-1,mul(U,W)),src.mono(3,-h))
    rhs=add(scale(a,add(mul(src.mono(3,h),V),scale(-1,mul(U,L)))),
            scale(a*a,mul(U,G4)),scale(-a**3,mul(U,U)),
            mul(add(V,scale(-a,U)),[0,e,d]),[0,0,0,-p3,0,-p5,-p6])
    def pi(i):return coef(rhs,i)-coef(rhs,8)*V[i]
    P=[p0,p1,p2,pi(3)+p8*H,p4,pi(5)+p8*B,pi(6)+p8*A,p7,p8,p9,p10,p11]
    R=add(scale(r8,V),[r0,r1,r2,0,r4])
    if read:return T,V,W,U,G4,P,R,h
    return add(mul(T,mul(T,V)),mul(T,P),R)


def jac(t):
    y=out(t)
    mat=[]
    for j in range(31):
        c=t[:];c[j]+=101
        yy=out(c)
        mat.append([(coef(yy,i)-coef(y,i))//101%101 for i in range(31)])
    a,piv=reduced(mat[:30],31)
    k,=set(range(31))-set(piv)
    lam=[1 if i==k else -a[piv.index(i)][k]%101 for i in range(31)]
    return y,lam,src.det_mod(mat,101)[0]


def pencil(Y,m):
    def poly(a):return nmod_poly(a,101)
    s=poly([0,1])
    def syseq(i):
        a=[poly([m[i+j]]) for j in range(11)]
        b=poly([-m[12+i]])
        if i==7:b+=s
        if i==9:a[10]-=2*s;b-=Y[30]*s
        if i==10:a[9]-=2*s;b-=Y[29]*s
        return a+[b]
    M=[syseq(i) for i in range(11)]
    def cramer(j):
        cols=list(range(11))
        if j!=11:cols[j]=11
        def eval0(a,x):return int(a(x))
        def f(x):
            mat=[[eval0(row[i],x) for i in cols] for row in M]
            return src.det_mod(mat,101)[0]
        ans=poly([])
        for x in range(4):
            h0=poly([1])
            for z in range(4):
                if z!=x:h0*= (s-z)*pow(x-z,-1,101)
            ans+=f(x)*h0
        assert int(ans(4))==f(4)
        return ans
    ts=[cramer(j) for j in range(12)]; dd=ts[-1]
    assert dd.degree()==2 and dd.gcd(ts[0])==1
    assert all(pp.degree()<=2 for pp in ts[9:])
    A=Y[30]*dd-2*ts[10]
    B=Y[29]*dd-2*ts[9]
    k=ts[10]-A
    l=ts[9]-B
    c4=Y[28]*dd**2-2*ts[8]*dd-2*Y[30]*ts[10]*dd+3*ts[10]**2
    M0=ts[8]*dd-c4-k*A
    c3=(Y[27]*dd-2*ts[7]-2*Y[30]*ts[9]-2*Y[29]*ts[10])*dd+6*ts[10]*ts[9]
    c2=(Y[26]*dd-2*ts[6]-2*Y[30]*ts[8]-2*Y[29]*ts[9]-2*Y[28]*ts[10])*dd**2+(3*Y[30]*ts[10]**2+6*ts[10]*ts[8]+3*ts[9]**2)*dd-4*ts[10]**3
    f=ts[7]*dd-c3-A*l-B*k
    g=ts[6]*dd**2-c2-k*c4-l*B*dd-M0*A
    return ts,dd,f,g,s


def recovery(Y,m):
    def poly(a):return nmod_poly(a,101)
    ts,dd,f,g,s=pencil(Y,m)
    assert dd==poly([69,31,17])
    assert f==poly([30,18,88,68,36,54]) and g==poly([2,30,66,16,95,34,74,24])
    assert f.gcd(g)==s+18
    assert dd(0)!=0 and f(0)!=0
    T=out(SAMPLE,True)[0]
    assert sum(m[i+7]*c for i,c in enumerate(T))%101==83
    assert all(int(ts[i](83))==int(dd(83))*T[i]%101 for i in range(11))
    print("Degree 2 pencil, minors, degrees 5 and 7, gcd s+18 verified.")


def check_raw():
    for z in [Q(-3,5),Q(2,7)]:
        sample=list(map(Q,SAMPLE))
        sample[-1]=z
        T,V,W,U,G4,P,R,h=out(sample,True)
        alpha,d,e=sample[14:17]
        beta=1/z
        C8=add(V,scale(-alpha,U),[-beta])
        shift=add(scale(-alpha,G4),scale(2*alpha**2,U),scale(beta,W),[0,e,d])
        other=add(T,scale(alpha,C8),shift)
        Q0=add(mul(T,V),P)
        low=add(Q0,scale(-1,mul(C8,other)))
        low=add(low,scale(-coef(low,8),C8))
        assert h and all(not c or i in (0,1,2,4) for i,c in enumerate(low))
        assert out(sample)==add(mul(T,Q0),R)
    print("Direct inverse of both rational branches verified.")


def constant_axis():
    from sympy import symbols,expand
    X,A,B,C,D,M,Z,E,k,l,F,G,I,J,m,a,v=symbols("X A B C D M Z E k l F G I J m a v")
    chi=A*l+B*k-2*k*l
    V=X**8+A*X**6+B*X**5+C*X**4+chi*X**3+D*X**2+Z*X+E
    W=X**4+k*X**2+l*X+M
    U=X**4+(A-k)*X**2+(B-l)*X
    L=F*X**6+G*X**5+I*X**4+(k*G+l*F)*X**3+J*X**2+m*X-M*E
    xi=expand(-U*L+a*U*(V-U*W)-a*a*U**2+(V-a*U)*(F*X**2+G*X)-v*L)
    def pi(i):return expand(xi.coeff(X,i)-xi.coeff(X,8)*V.coeff(X,i))
    p6,p5,p3=[pi(i) for i in (6,5,3)]
    assert p6.diff(J)==p5.diff(m)==-1 and not p6.diff(m) and not p5.diff(J)
    res=expand(p3.subs({J:J+p6,m:m+p5}))
    assert res.diff(D)==G


def check():
    check_raw()
    constant_axis()
    Y,m,det=jac(SAMPLE)
    assert det==89 and m[3]==65
    recovery(Y,m)
    f=sextic(list(map(Q,Y)))
    assert f.all_coeffs()==[-192,256,420,-118,91,0,-16]
    test_prime(f,71)
    assert [candidate(m,j) for j in (1,2,4)]==[(36,1),(74,35),(18,69)]
    assert conormal_test(m,[a%101 for a in Y])==(55,[74,36,4,41,74],16)
    print("B Jacobian 89, normal[3]=65. A sextic and C norm exclusions verified.")


if __name__=='__main__':
    check()
