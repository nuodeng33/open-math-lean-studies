"""Third order poles for the cubic A pencil with bounded quartic and u/K,w/K,ell/K."""
import sympy as sp
from a_high_norm import pole_row,p,q,t,rho,U,W,A,B,o
from a_critical_potential import graph,equations,coefficients
from a_critical_infinity import sextic
from a_shift_zero import names


def check_heads():
    rows=[pole_row(i) for i in range(7)]
    assert rows[0].subs({0:0})==-t/4
    assert [x.derivative(22) for x in rows]==[0]*6+[2*U*rows[0].context().gen(0)**3]
    h0,h1,h2,h3,h4,h5,h6=[x.subs({0:0,36:0}) for x in rows]
    g=-h3.derivative(39)
    I,J=U*q,W*p
    y=q*h1-p*h2-(2*rho-1)*(I-J)
    assert h1.derivative(3)==3*p/4
    assert h3-q*h1-p*h2==(o/4-rho)*g+(o/4-2*rho)*(I+J)
    assert h4==(rho**2-rho+o/8)*(I+g/2)+(-rho**2-rho/2+o/8)*J
    assert h5==-2*rho*(rho-o/4)*(I-J)
    assert h6-A*h5==p*(I/16-g*rho*(rho-o/4))
    for f in (g,y):
        assert all(i in (5,6,14,16,17,19,37,38) or not n for i,n in enumerate(f.degrees()))
    assert all(f.degrees()[39]<=2 for f in rows)
    assert rows[1].derivative(39)==2*U and rows[2].derivative(39)==2*W
    assert rows[5].derivative(39).derivative(39)==-4*(I-J)
    assert h5.derivative(39).subs({39:0})==(I-J)/2
    return g,y


def bridge(g,y):
    rows=graph()
    phi=equations(rows)
    f,D,_=sextic(phi,coefficients(rows,phi))
    r=sp.Symbol("p")
    H=names[21]*names[20]-4*names[18]/3
    def restrict(F):
        args={5:(names[20]-H/r)/4,6:(names[21]-r)/4,37:r,38:H/r}
        return sum(sp.Rational(str(v))*sp.prod((args[i] if i in args else names[i])**n
                   for i,n in enumerate(m) if n) for m,v in F.to_dict().items())
    assert sp.cancel(restrict(g)+2*D)==0
    assert sp.cancel(restrict(y)+r*D.diff(r))==0
    print("The same Laurent function D and its derivative parameterize both systems.")


def signs():
    p,q,x,g,y,d,h=sp.symbols("p q x g y d h")
    i,j=(h+d)/2,(h-d)/2
    A=(sp.Rational(1,4)-x)*g+(sp.Rational(1,4)-2*x)*h
    B=(x*x-x+sp.Rational(1,8))*(i+g/2)+(-x*x-x/2+sp.Rational(1,8))*j
    C=-2*x*(x-sp.Rational(1,4))*d
    R=(2*x-1)*d+y
    P=64*x**3-24*x**2-4*x+1
    assert sp.expand(sp.resultant(A,B.subs({d:0}),h)+g*P/64)==0
    assert [sp.sign(P.subs({x:z})) for z in (-1,0,sp.Rational(1,8),sp.Rational(1,4),1)]==[-1,1,1,-1,1]
    jac=sp.Matrix([R,A,B,C]).jacobian([d,h,g,x])
    for val,den in ((0,128),(sp.Rational(1,4),512)):
        assert sp.expand(jac.det().subs({h:0,g:0,x:val})-d/den)==0
    jac[:,2]=sp.Matrix([1,0,0,0])
    ht=(1-4*x)*g/(8*x-1)
    N=64*x**2-8*x+1
    assert sp.cancel(jac.det().subs({d:0,h:ht})-g*x*(4*x-1)**2*N/(32*(8*x-1)))==0
    mu=-(i/16-g*x*(x-sp.Rational(1,4)))/(2*i)
    assert sp.cancel(mu.subs({d:0,h:ht})+N/32)==0
    # Relative variables (U,W,lambda,xi,b,a) -> (T,lambda,d,h,p,xi)
    # Last two columns in d,h are immaterial by the T,p block.
    det=sp.Matrix([[0,0,0,0,-3*p,-3*q],[0,0,1,0,0,0],[q,-p,0,0,0,0],
                   [q,p,0,0,0,0],[0,0,0,0,0,-4],[0,0,0,1,0,0]])
    assert det.det()==-24*p*p*q
    print("All 30 heads simple. Real lifts all at sign(-H).")

def raw_chart():
    from a_shift_high import K,u,w,l,g,ee,ctx
    args=list(ctx.gens())
    args[1:5]=[K*u,K*w,K*l,K**3*g]
    cuts=[]
    for eq in ee:
        raw=eq.compose(*args)
        deg=raw.degrees()[0]
        cuts.append(ctx.from_dict({m:c for m,c in raw.to_dict().items() if m[0]==deg}).subs({0:1}))

    from a_shift_zero import symbols,names
    Y=sp.Matrix([symbols(f) for f in cuts])
    x=names[4]
    aa,bb=names[6],names[5]
    uu,vv,ll=names[1:4]
    mat=Y[:6,:].jacobian([uu,vv,ll,x,bb,aa])
    P=64*x**3-24*x*x-4*x+1
    # H=p=q=1, prescribe a root of D or D'.
    par={**{names[j]:0 for j in range(7,35) if j not in (14,16)},
         names[18]:-sp.Rational(3,4),names[20]:1}
    r=sp.Symbol("p0")
    D=sp.cancel(Y[3].diff(x).subs(par).subs({aa:-r/4,bb:(1-1/r)/4})/2)
    for case in range(2):
        if case==0:
            z={names[16]:0}
            z[names[14]]=sp.solve(D.subs(z).subs({r:1}),names[14])[0]
            R=-D.diff(r).subs(z).subs({r:1})
            U0=R/(2*(1-2*x))
            V0=-U0
            mod=x*(x-sp.Rational(1,4))
            mu=-sp.Rational(1,32)
        else:
            z={names[14]:0}
            z[names[16]]=sp.solve(D.diff(r).subs(z).subs({r:1}),names[16])[0]
            U0=(4*x-1)*D.subs(z).subs({r:1})/(8*x-1)
            V0=U0
            mod=P
            mu=-(64*x*x-8*x+1)/32
        z.update({**par,aa:-sp.Rational(1,4),bb:0,uu:U0,vv:V0})
        z[ll]=sp.solve(Y[1].subs(z),ll)[0]
        def reduce_val(val):
            num,den=sp.fraction(sp.cancel(val))
            return sp.rem(num*sp.invert(den,mod,x),mod,x)
        assert all(reduce_val(v0)==0 for v0 in Y[:6,:].subs(z))
        assert reduce_val(Y[6].subs(z)+2*U0*mu)==0
        det=reduce_val(mat.subs(z).applyfunc(reduce_val).det(method='berkowitz'))
        Dd=D.subs(z).diff(r)
        if case==0:
            for w0 in (0,sp.Rational(1,4)):
                assert det.subs({x:w0})<0
        else:
            den=D.subs(z).subs({r:1})*Dd.diff(r).subs({r:1})
            assert den
            assert reduce_val(det+sp.Rational(9,32)*den*x*(4*x-1)**2*
                              (64*x**2-8*x+1)/(8*x-1))==0
    print("Raw seven rows confirm both factors, both pole coefficients and relative orientation.")


if __name__=="__main__":
    bridge(*check_heads())
    signs()
    raw_chart()
