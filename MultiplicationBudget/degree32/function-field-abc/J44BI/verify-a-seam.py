"""Exact tests for J44BI. Python 3.11+, SymPy; --cross adds python-flint."""
import sys
import sympy as s


def identities():
    X,A,B,C,d,E,F,u,v,z,w,H,I,J,K,L6,L5,L3,t,r = s.symbols(
        "X A B C d E F u v z w H I J K L6 L5 L3 t r")
    a=(u+z)/2; b=(v+w)/2; k=(u-z)/2; l=(v-w)/2
    U=u-A; V=v-B
    L=X**4+k*X**2+l*X
    e=X**4+a*X**2+b*X
    D=X**8+A*X**6+B*X**5+d*X**4+C*X**3+E*X**2+F*X
    S=H*X**12+I*X**10+J*X**9+K*X**7
    delta=L6*X**6+L5*X**5+L3*X**3
    W=S-D*e*L-s.expand(S-D*e*L).coeff(X,12)*D*L
    def pair(Y):
        Y=s.expand(Y)
        g,h,j=[Y.coeff(X,i) for i in (10,9,7)]
        return [s.expand(p.subs(w,r/z)) for p in (j-A*h-B*g,z*h-w*g)]
    (a0,b0),(a1,b1),(a2,b2)=map(pair,(e*delta,2*W,-e*(L**2-D)))
    def ok(y):
        assert s.expand(y)==0
    c0=L3+(u/2-A)*L5+(v/2-B)*L6
    c2=C-2*A*B+3*(A*v+B*u)/2+r/2-3*u*v/2
    ok(a0-c0-(z*L5+r*L6/z)/2)
    ok(a2-c2-(z*V+r*U/z)/2)
    ok(b0-z*L5+r*L6/z)
    ok(b2+z*V-r*U/z)
    assert z not in a1.free_symbols and a1.coeff(K)==2
    rem=s.expand(b1+v*z**3/4+r**3/(2*z**3))
    assert K not in b1.free_symbols
    assert {term.as_powers_dict()[z] for term in s.Add.make_args(rem)}=={-1,1}
    x=A+u; y=B+v; j=C+A*v+B*u+(u*v-r)/2-3*x*y/4
    p_alpha=r+j+5*U*V/4
    ok(c2-(p_alpha-5*U*V/2))
    for m,n,sg in [(a,b,1),(k,l,-1)]:
        ok((C-A*n-B*m+2*m*n).subs(w,r/z)-c2-2*U*V-sg*(V*z+U*r/z)/2)
    # Coefficient of X^-1 in W/D is the same as in S_full/D.
    i1=s.expand((1-A*X**2-B*X**3)*(s.expand(W).coeff(X,10)+
             s.expand(W).coeff(X,9)*X+s.expand(W).coeff(X,8)*X**2+
             s.expand(W).coeff(X,7)*X**3)).coeff(X,3)
    ok(a1-2*i1.subs(w,r/z))
    print("pair, guards, kappa, endpoint coefficients: exact identities OK")


def negative():
    X,q,n=s.symbols("X q n")
    S=X**16+s.Rational(3,2)*X**7
    R=X**14+X**13-s.Rational(5,2)*X**11+2*X**7-n*(X**6+X**5-s.Rational(3,2)*X**3)
    y=s.expand(S-q*R); h={0:s.S.One}
    for i in range(1,10):
        h[i]=s.expand((y.coeff(X,16-i)-sum(h[j]*h[i-j] for j in range(1,i)))/2)
    assert s.expand(32*h[9]+5*q**4-13*q**3+32*q-24)==0
    assert s.diff(h[9],q).subs(q,s.Rational(13,10))<0
    D=sum(h[i].subs(q,1)*X**(8-i) for i in range(9))
    d=s.expand(S-R-D*D)
    assert [d.coeff(X,i) for i in (6,5,3)]==[
        n-s.Rational(27,128),n+s.Rational(113,128),-3*n/2-s.Rational(81,128)]
    assert s.expand(d.coeff(X,3)+3*(d.coeff(X,6)+d.coeff(X,5))/4)==-s.Rational(33,256)
    assert s.Rational(27,128)+s.Rational(33,256)+s.Rational(13,16)**2==1
    print("q=0 obstruction, parameter >=1: quartic and square bound OK")


def cross():
    from flint import fmpq as Q, fmpq_poly as P, fmpq_mat as Mat
    X=P([0,1]); I=[3]+list(range(5,31))
    W8=[8,6,5,4,3,2,1,0]
    def poly(a,p):
        return sum((k*X**j for k,j in zip(a,p)),P())
    def root(Y):
        H=X**16
        for j in range(15,-1,-1):
            H+=((Y-H*H)[16+j]/2)*X**j
        return H
    def raw(vv,d0):
        # Ordered A, with D's four E terms fixed, T=DL-P.
        A,B,C,k,l,p6,p5,p3,om,a,b,ga=vv[:12]
        q,nu,n4,n2,n1,r,s0=vv[20:]
        D=X**8+A*X**6+B*X**5+C*X**3+d0
        T=D*(X**4+k*X**2+l*X)-poly((p6,p5,p3),(6,5,3))
        M=(T+om*D)*(X**4+a*X**2+b*X)+ga*T+poly(vv[12:20],W8)
        N=q*T+nu*D+poly((n4,n2,n1),(4,2,1))
        return M*M-N*N+r*T+s0*D
    def main(r,z,t,d6,d5):
        A,B,C,u,v,nu=map(Q,(1,2,3,2,3,2))
        A0=1/(nu**2); w=r/z
        k=(u-z)/2; l=(v-w)/2; a=(u+z)/2; b=(v+w)/2
        h=C-A*l-B*k+2*k*l; he=C-A*b-B*a+2*a*b
        assert h*he!=0
        d0=-2*X**4+X**2-X+1
        D=X**8+A*X**6+B*X**5+C*X**3+d0
        L=X**4+k*X**2+l*X; e=X**4+a*X**2+b*X
        S=X**16+(A+u)*X**14+(B+v)*X**13-3*X**12+(C+A*v+B*u+(u*v-r)/2)*X**11+4*X**10+5*X**7+X**2-1
        delta=d6*X**6+d5*X**5
        def pair(S,delta):
            p=(S-D*L*e)[12]
            W=S-D*L*e-p*D*L
            g=e*delta+2*t*W-t*t*e*(L**2-D)
            return (g[7]-A*g[9]-B*g[10],z*g[9]-w*g[10],g[10]/(2*t*z),p)
        S-=pair(S,delta)[1]/(2*t*z)*X**9
        delta-=pair(S,delta)[0]*X**3
        a0,b0,om,p=pair(S,delta); assert a0==b0==0
        R=(S-D**2-delta)/A0
        Y=S**2+R
        pp=(delta-t*t*(L**2-D))/(2*t)
        P0=poly([pp[i] for i in (6,5,3)],(6,5,3))
        T=D*L-P0
        ga=p-om
        M=S+nu**2/2
        V8=M-(T+om*D)*e-ga*T
        assert V8.degree()<=8 and V8[7]==0
        vv=[A,B,C,k,l,pp[6],pp[5],pp[3],om,a,b,ga]+[V8[j] for j in W8]+[
            Q(0),nu,nu*t,nu*t*k,nu*t*l,2*t/A0,t*t/A0]
        Z=raw(vv,d0)
        assert Z[32]==1 and Z[31]==0 and all((Y-Z)[i]==0 for i in I)
        # Read actual 3rd/4th/5th multiplication gates (the first two are X^2,X^4).
        c=A/2+1; m=(C-c*B)/(A-2*c)
        Dg=(X**4+c*X**2+m*X)*(X**4+(A-c)*X**2+(B-m)*X)
        def inE(p):
            return all(p[j]==0 for j in range(p.degree()+1) if j not in (4,2,1,0))
        assert inE(D-Dg)
        def lift(L,Z,h):
            k=L[2]; l=L[1]
            e4=(Z[3]-l*Z[6]-k*Z[5]+Z[8]*(l*A+k*B-C))/(-h)
            E0=e4*X**4+(Z[6]-Z[8]*A+e4*(A-k))*X**2+(Z[5]-Z[8]*B+e4*(B-l))*X
            assert inE(Z-E0*L-(Z[8]-e4)*D)
        lift(L,-P0,h); lift(e,V8,he)
        # Every output is at most quadratic in each independent coordinate.
        columns=[]
        for i in range(27):
            pp=vv.copy(); mm=vv.copy()
            pp[i]+=1; mm[i]-=1
            columns.append((raw(pp,d0)-raw(mm,d0))/2)
        J=Mat([[col[i] for col in columns] for i in I])
        det=J.det()
        assert det!=0
        # Compute the differential of R15 via sqrt at infinity, starting at the raw Y.
        assert root(Z)==S
        col=columns[20]
        rem,_=divmod(col,S)
        assert (col-rem*S)[15]==-2*nu*he
        return int(det>0)
    rows=[main(*map(Q,(r,z,t,d6,d5))) for r in (-2,4) for z in (-3,3)
          for t in (-2,2) for d6,d5 in [(1,2),(-1,2),(1,-2),(-1,-2)]]
    print("raw A, three gate identities, transverse R15 derivative, full 27x27 Q Jacobian:",
          len(rows), "cases;",sum(rows),"positive,",len(rows)-sum(rows),"negative")


if __name__=="__main__":
    assert __debug__
    identities()
    negative()
    if "--cross" in sys.argv:
        cross()
    print("J44BI OK")
