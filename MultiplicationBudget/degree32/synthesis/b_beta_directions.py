"""B conormal filters and both divisions for the last unbounded variables."""
import sympy as sy
from flint import fmpq_mpoly_ctx
from quarter_jet import div,add,mul,scale
from c_wall_duals import reduced
from b_beta_orientation import SAMPLE,jac

Ysample,m,det=jac(SAMPLE)


def quad(p,m):
    a2,b2,c2=[sum(i*j for i,j in zip(m,mul(aa,bb)))%101 for aa,bb in [(p[0],p[0]),(p[0],p[1]),(p[1],p[1])]]
    return (b2*b2-a2*c2)%101

def limit(j,m=m):
    rows=[[m[i+k] for k in (1,2,3,4,5,6,8)] for i in (0,1,2,4)]
    rows.append([(m[3]*m[i+j]-m[j]*m[i+3])%101 for i in (1,2,3,4,5,6,8)])
    r,piv=reduced(rows,7)
    assert len(piv)==5
    basis=[]
    for f in sorted(set(range(7))-set(piv)):
        dd=[int(f==i) if i not in piv else -r[piv.index(i)][f]%101 for i in range(7)]
        basis.append([0]+dd[:6]+[0]+dd[-1:])
    v0=quad(basis,m)
    return v0,pow(v0,50,101)


def filters():
    assert limit(5)==(18,100) and limit(6)==(74,100)
    M,N,p=Ysample[30],Ysample[29],Ysample[27]
    assert (M%101,N%101,p%101,(7*M*N-8*p)%101)==(83,12,25,5)
    assert (24*m[8]+6*M*m[6]+6*N*m[5]-4*M*N*m[3]+38*p*m[3]*pow(7,-1,101))%101==98
    print("Two octic kernels, discriminants 18 and 74, and final obstruction 98 verified.")


def top():
    X=sy.Symbol('X')
    for t,j in ((X**12+X**10,10),(X**12+X**9,9)):
        v,y0=sy.div(X**32,t**2,X)
        p,r=sy.div(y0,t,X)
        w,l=sy.div(t,v,X)
        def pi(a,i):
            return a.coeff(X,i)-a.coeff(X,8)*v.coeff(X,i)
        if j==10:
            assert [pi(a,i) for a in (p,r) for i in (10,6)]==[-6,1,-1,0]
        else:
            A,B=v.coeff(X,6),v.coeff(X,5)
            k,e=w.coeff(X,2),w.coeff(X,1)
            assert p.coeff(X,11)==-4 and v.coeff(X,3)-A*e-B*k+2*k*e==0
            assert l.coeff(X,3)-k*l.coeff(X,5)-e*l.coeff(X,6)==-18


def leading():
    ctx=fmpq_mpoly_ctx.get(["z","A","B","f","g","r","h","t","s","w","k","l",
                            *["Y"+str(i) for i in range(31)]])
    z,A,B,f,g,r,h,t,s,w,k,l,*Y=ctx.gens()
    one=ctx.constant(1)
    zero=ctx.constant(0)
    T=[zero,w*z,s*z,r*z,t*z,g*z,f*z,h,z,B+l,A+k,zero,one]
    Y=[*Y,zero,one]
    Y[30]=3*A+2*k
    Y[29]=3*B+2*l
    Y[27]=2*h+2*(A+k)*(B+l)+2*A*(B+l)+2*B*(A+k)+h-A*l-B*k
    V,Y0=div(Y,mul(T,T))
    assert (V[6],V[5],V[3])==(A,B,h-A*l-B*k)
    P,R=div(Y0,T)
    a,b,F,G,R3,T7,K,L=sy.symbols('a b f g r T7 K L')
    def form(pp,i,power):
        x=pp[i]-pp[8]*V[i] if i<=8 else pp[i]
        assert x.degrees()[0]==power
        ans=0
        for mm,cc in x.to_dict().items():
            if mm[0]!=power:continue
            assert not any(mm[7:10]) and not any(mm[12:])
            ans+=sy.Rational(str(cc))*sy.prod(y**j for y,j in zip((a,b,F,G,R3,T7,K,L),mm[1:7]+mm[10:12]))
        return ans
    M,N,p=sy.symbols('M N p')
    ka=(M-3*a)/2
    lb=(N-3*b)/2
    hv=(-M*N-3*a*b+2*p)/6
    change={K:ka,L:lb,T7:hv}
    c=sy.Symbol("c")
    return [sy.expand((form(R,i,d+3)-c*form(P,i,d)).subs(change))
            for i,d in [(11,1),(10,2),(9,2),(7,2),(6,3),(5,3),(3,3)]]


def last():
    a,b,f,g,r,M,N,p,c=sy.symbols('a b f g r M N p c')
    eq=leading()
    for aa,ff,mm,hi,lo in [(a,f,M,1,4),(b,g,N,2,5)]:
        assert eq[hi]==sy.expand((3*c+2)*mm-(6*c+3)*aa-(6*c+5)*ff)
        assert eq[lo]==sy.expand(-c*mm-(2*c+1)*aa+(6*c+1)*ff)
        det=sy.Matrix([eq[hi],eq[lo]]).jacobian([aa,ff]).det()
        assert sy.expand(det+8*(2*c+1)*(3*c+1))==0
    rest=sy.Matrix([eq[0],eq[3],eq[6]])
    h=8*p-7*M*N
    u=rest.subs({a:M/4,b:N/4,f:M/4,g:N/4})
    mat=sy.Matrix.hstack(u.diff(r),u.subs(r,0))
    assert sy.expand(12*mat[:2,:].det()-h*(3*c**2+3*c+1))==0
    assert sy.expand(12*mat[1:,:].det()-h*c**2)==0
    v=rest.subs({c:-sy.S(1)/2,f:M/4,g:N/4})
    assert sy.expand(2*v[0]-4*v[1]+v[2]+h/48)==0
    w=rest.subs({c:-sy.S(1)/3,f:(M-a)/3,g:(N-b)/3})
    assert sy.expand(9*w[0]-5*M*N+4*M*b+4*N*a-21*a*b+6*p-30*r)==0
    assert sy.expand(18*w[1]-M*N+5*M*b+5*N*a-21*a*b-6*r)==0
    print("All seven leading pairs, two minors, and the two singular ratios verified.")


if __name__=='__main__':
    filters()
    top()
    last()
