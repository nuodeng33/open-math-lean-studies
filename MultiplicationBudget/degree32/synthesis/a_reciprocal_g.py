"""The isolated g-pole chart of the A pencil, finite nonzero K and bounded u,w,ell."""
from flint import fmpq, fmpq_mat
import sympy as sp
from a_shift_high import ctx,K,u,w,l,g,b,a,ee,S,R,B,L,T,p,q,one,zero


def lim():
    jac=[f.subs({1:0,2:0,4:0}) for f in ee[:4]]
    I=q*jac[1]-p*jac[2]
    axis=list(ctx.gens())
    axis[34]+=2*L
    assert not L.compose(*axis)
    assert [f.degrees()[4] for f in ee]==[0,1,1,1,2,2,2]
    assert [f.derivative(4) for f in ee[1:4]]==[2*u,2*w,2*L]
    quad=[f.derivative(4).derivative(4)/2 for f in ee[4:]]
    assert quad==[-L+q*u-p*w,2*(p*w-q*u),2*p*L-2*T*u+2*a*(p*w-q*u)]
    for f in ee[4:]:
        assert not f.derivative(4).subs({1:0,2:0,4:0}).compose(*axis)
    assert [f.derivative(22) for f in ee]==[0]*6+[2*K**3*u]
    eqs=[L,jac[0],I,jac[3]]
    for i,(f,s) in enumerate(zip(eqs,(-one/2,K,q*K**2,K**2))):
        cols=(34,30,29,26)
        assert f.derivative(cols[i])==s
        assert not any(f.derivative(c) for c in cols[i+1:])
    assert I.derivative(28)==-p*K**2
    print("Combined leading rows, triangular graph and exceptional p=q=0 control verified.")
    return [jac[0],L,I,jac[3]],jac


def scaled(f,m,n):
    # Use slot 0 for s=1/K. Take (2T)^m/K^n times f with L=0.
    result=zero
    assert f.degrees()[3]<=m
    for i in range(m+1):
        terms={}
        for k,c in f.to_dict().items():
            if k[3]==i:
                assert n-k[0]-i>=0 and k[1]==k[2]==k[4]==0
                terms[(n-k[0]-i,0,0,0,*k[4:])]=c
        result+=ctx.from_dict(terms)*(B+K*R[15])**i*(2*T)**(m-i)
    return result


def project(eqs):
    v=scaled(eqs[0],2,3)
    assert not v%T
    F,C,Y=v//T,scaled(eqs[2],2,4),scaled(eqs[3],3,4)
    s=K
    assert [f.degrees()[0] for f in (F,C,Y)]==[3,3,4]
    assert F.subs({0:0})==-T**2
    assert F.derivative(0).derivative(0).derivative(0)==6*R[15]**2
    assert not any(F.derivative(i) for i in (9,29,26))
    assert not C.derivative(26)
    assert C.derivative(9)==-4*T**2*q*s
    assert C.derivative(29)==4*T**2*q*s**2
    assert Y.derivative(26)==8*T**3*s**2
    print("Reduced row degrees in s are 3,3,4. Moving S2 certifies the linear remainder.")
    return F,C,Y

def eval_poly(f,point):
    return f.subs(point).leading_coefficient()


def sample(eqs,jac,scaled_rows,number):
    vv={j:fmpq(number) for j in range(35)}
    for f,c in zip([eqs[1],eqs[0],eqs[2],eqs[3]],(34,30,29,26)):
        vv[c]-=eval_poly(f,vv)/eval_poly(f.derivative(c),vv)
    assert not any(f.subs(vv) for f in eqs)
    assert all(f.subs(vv) for f in (T,p,q,jac[1],jac[2]))
    M=fmpq_mat([[eval_poly(f.derivative(i),vv) for i in (0,3,5,6)] for f in eqs])
    assert M.det()=={1:fmpq(-350631,64),2:fmpq(303943909376)}[number]
    tags=[vv[j] for j in (34,30,29,26)]
    tv=eval_poly(T,vv)
    vv[0]=1/vv[0]
    N=fmpq_mat([[eval_poly(f.derivative(i),vv) for i in (0,5,6)] for f in scaled_rows])
    s=sp.Symbol("s")
    def pol(f):
        t=f.subs({j:v for j,v in vv.items() if j})
        return sp.Poly(sum(sp.Rational(str(c))*s**m[0] for m,c in t.to_dict().items()),s,domain=sp.QQ)
    F,C,Y=map(pol,scaled_rows)
    rem=C.rem(F)
    lin=F.rem(rem)
    assert rem.degree()==2 and lin.degree()==1
    assert -lin.TC()/lin.LC()==sp.Rational(1,number)
    assert not Y.eval(sp.Rational(1,number))
    assert N.det()*M.det()*tv<0
    print("K",number,"tags",tags,"4x4",M.det(),"T",tv,"lift",lin.monic().as_expr())


if __name__=="__main__":
    eqs,jac=lim()
    rows=project(eqs)
    for i in (1,2):
        sample(eqs,jac,rows,i)
