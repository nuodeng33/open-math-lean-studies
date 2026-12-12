"""A cubic pencil. Gradient reduction and a finite cover of degree 108."""
import sympy as sp
from a_shift_zero import symbols,names
from a_shift_high import (ctx,one,zero,K,u,l,g,a,b,S,R,L,D,Z,e,ee,
                          div,mul,minus,times,plus,residue)


def graph():
    # Set u=w=0 without dividing the corresponding rows by those variables.
    F=minus(times(K,D),times(l,Z))
    F[3]+=L
    j0,rem=div(mul(F,F),S)
    Q=[zero]*5
    Q[4]=g
    for j,c in [(2,a),(1,b)]:
        Q[j]=c*g+K**3*(S[12+j]-4*c)/8-rem[12+j]/2-K*R[12+j]/2
    sh=times(one/2,j0)
    sh[0]+=g-K**3/8
    n=plus(times(K,F),Q)
    r=plus(minus(minus(times(K**3,R),times(2*K*K,mul(S,sh))),times(K,mul(sh,sh))),mul(n,n))
    h=r[8]-D[8]*r[12]+l*(r[12]//K)
    assert (h-r[8]+D[8]*r[12])*K==l*r[12]
    rows=[vv.subs({1:0,2:0}) for vv in ee[:4]]+[h]
    assert rows[3].derivative(4)==2*L==-rows[0].derivative(3)
    assert h.derivative(4).derivative(4)==2
    tags=(30,29,28,26,27)
    assert [[vv.derivative(i) for i in tags] for vv in rows]==[
        [K,0,0,0,0],[0,K**2,0,0,0],[0,0,K**2,0,0],
        [0,-2*b*K**2,-2*a*K**2,K**2,0],[0,0,0,0,K**3]]
    print("Finite graph: h monic quadratic, opposite L pivots and triangular target derivatives.")
    return rows


def equations(rows):
    args=list(ctx.gens())
    args[3]=K*l
    out=[]
    for pp,den in zip(rows[:3],[K,K**2,K**2]):
        pp=pp.compose(*args)
        out.append(pp//den)
        assert den*out[-1]==pp
    out[2]+=(a-S[14])*out[0]
    # res X^j U (R/S - K S/(U^2 - K/4)).
    U=plus(e,[l])
    den=plus(mul(U,U),[-K/4])
    for j in range(3):
        y=[zero]*j+U
        assert out[j]==residue(mul(y,R),S)-K*residue(mul(y,S),den)
    # Integrate in the three variables, setting the additive constant to zero.
    phi=zero
    for j,vv in zip((3,5,6),out):
        for mm,cc in vv.to_dict().items():
            m=list(mm)
            m[j]+=1
            phi+=ctx.from_dict({tuple(m):cc})/sum(m[i] for i in (3,5,6))
    assert [phi.derivative(j) for j in (3,5,6)]==out
    print("Three exact moment equations and common primitive verified.")
    return phi

def infinity(phi):
    parts={}
    for mm,c in phi.to_dict().items():
        d=17-4*mm[3]-3*mm[5]-2*mm[6]
        assert d>=0
        parts[d]=parts.get(d,zero)+ctx.from_dict({mm:c})
    f=parts[0]
    assert f==K*b*(-4*l**3*a-2*l*l*b*b+10*l*l*a**3+10*l*b*b*a*a-6*l*a**5
                   +b**4*a-5*b*b*a**4+a**7)
    assert 1 not in parts and not parts[2].subs({5:0})
    assert 7*parts[3].subs({5:0})==K*S[13]*(7*l**3*a-14*l*l*a**3+7*l*a**5-a**7)
    d,v=sp.symbols("d v")
    pol=symbols((f//(K*b)).subs({6:1})).subs({names[5]**2:v,names[3]:d})
    disc=sp.discriminant(pol,v)
    assert disc==4*d**4-24*d**3+80*d**2-76*d+21
    assert sp.gcd(disc,disc.diff(d))==1
    roots=pol.subs({v:0})
    assert sp.expand(roots+(2*d-1)*(2*d*d-4*d+1))==0
    assert sp.gcd(roots,7*d**3-14*d**2+7*d-1)==1
    # lambda-axis: assign a and b orders 2 and 3 in that chart.
    axis=zero
    for m,c in phi.to_dict().items():
        deg=17-4*m[3]
        assert deg>=5
        if deg==5:
            axis+=ctx.from_dict({m:c})
    assert axis==K*l**3*(-4*a*b+b*S[14]+a*S[13]-S[11]/3)
    assert 13*14*15-(3*3*12+5*6)==24*108
    print("Three a-charts, one lambda-chart, lengths 3,3,3,5 before ramification. Degree 108.")

def zero_scale(phi):
    # Use row-reduced quadratic part. Eliminate lambda, then b.
    C=phi.subs({0:0})
    t=R[15]
    x=C.derivative(3).subs({3:0,5:0,6:0})
    z=R[13]-S[14]*t
    assert C.derivative(3)==t*l+R[14]*b+z*a+x
    j=[3,5,6]
    mat=sp.Matrix([[symbols(C.derivative(i).derivative(k)) for k in j] for i in j])
    assert mat.is_symmetric()
    assert mat[1,1]==mat[0,2]
    assert mat[1,2].diff(names[31])==mat[2,2].diff(names[30])==1
    yy=mat[0,0]
    assert yy==names[34]
    # Verify all principal limits with flint, weights in (K,lambda,b,a).
    def head(f,scale,deg):
        ans=zero
        for m,cc in f.to_dict().items():
            h=sum(m[i]*e for i,e in zip((0,3,5,6),scale))
            assert h<=deg
            if h==deg:
                ans+=ctx.from_dict({m:cc})
        return ans
    q=head(phi,(-9,4,3,2),8)-t*l*l/2
    assert q==K*phi.subs({j:0 for j in range(7,35)}).derivative(0).subs({0:0})
    assert head(phi,(-12,2,2,2),4)==head(C,(0,2,2,2),4)+K*b*a**7
    assert head(phi,(-11,3,3,2),6)==head(C,(0,3,3,2),6)+q.subs({3:0})
    assert head(phi,(-6,4,3,2),11)==q
    assert head(phi,(-4,4,0,0),8)==t*l**2/2+K*l**3*(-4*a*b+b*S[14]+a*S[13]-S[11]/3)
    print("K=0 finite Hankel matrix and four weighted charts checked.")

def coefficients(rows,phi):
    args=list(ctx.gens())
    args[3]=K*l
    args[4]=K*K*g
    E=rows[3].compose(*args)
    H=rows[4].compose(*args)
    assert not E%K**2 and not H%K**3
    E=E//K**2
    H=H//K**3
    dL=L.compose(*args)
    Y=E.subs({4:0})
    h1=H.derivative(4).subs({4:0})
    h2=H.subs({4:0})+b*phi.derivative(3)+a*phi.derivative(5)
    assert E==Y+2*dL*g
    assert H==K*g*g+g*h1+h2-b*phi.derivative(3)-a*phi.derivative(5)
    hfin=residue(mul([zero]*3+R,plus(e,[l])),S)
    assert h2.subs({0:0})==hfin+(S[14]*phi.derivative(5)+S[13]*phi.derivative(3)).subs({0:0})
    assert dL.subs({0:0})==-R[15]/2
    return dL,Y,h1,h2


def he(f,tup):
    def wt(m):
        return sum(m[i]*v for i,v in zip((0,3,5,6),tup))
    n=max(wt(m) for m in f.monoms())
    return n,ctx.from_dict({m:c for m,c in f.to_dict().items() if wt(m)==n})


def leads(eqs,tup,degs):
    cuts=[he(e,tup) for e in eqs]
    assert [d for d,c in cuts]==degs
    return [v for n,v in cuts]


def sign_at(expr,z,interval):
    # No root or pole anywhere in this rational isolating interval.
    l0,r0=interval
    ans=1
    for pp in sp.fraction(sp.cancel(expr)):
        pol=sp.Poly(pp,z,domain=sp.QQ)
        assert pol.eval(l0) and pol.eval(r0) and not pol.count_roots(l0,r0)
        ans*=int(sp.sign(pol.eval(l0)))
    return ans


def first(eqs):
    D,Y,h1,h2=leads(eqs,(-12,2,2,2),[0,8,-4,2])
    assert D==-R[15]/2 and Y==R[15]*a**4 and h1==-2*K*a**4
    D,Y,h1,h2=leads(eqs,(-11,3,3,2),[0,8,-3,5])
    val=a**4-3*b*b*a
    assert D==-R[15]/2 and Y==R[15]*val and h1==-2*K*val
    assert h2-K*val**2==K*a*a*(-15*b**4+21*a**3*b*b-a**6)
    x=sp.Symbol('x')
    p=sp.Poly(7*x*x-20*x+1,x)
    signs=[]
    for I,n in p.intervals(eps=sp.Rational(1,10**6)):
        assert n==1 and I[0]>0
        signs.append((sign_at((7*x-10)*(1-5*x+x*x),x,I),sign_at(-15+21*x-x*x,x,I)))
    assert signs==[(-1,-1),(-1,1)]
    print("First two escaping groups: 12 and 22 sheets; signs",signs)

def middle(phi,eqs):
    tup=(-9,4,3,2)
    rows=leads(eqs,tup,[0,8,-1,7])
    q=symbols(he(phi,tup)[1].subs({0:1,34:0}))
    k,x,y,z,tau=[names[i] for i in (0,3,5,6,34)]
    v=sp.Symbol('v')
    hits=[]
    for eps in (1,-1):
        p=sp.expand(q.diff(y).subs({x:eps})).subs({y**2:v})
        r=sp.cancel(q.diff(z).subs({x:eps})/y).subs({y**2:v})
        u,c=sp.Poly(sp.expand(p-5*z*r),v).all_coeffs()
        res=sp.Poly(sp.resultant(p,r,v),z,domain=sp.QQ)
        assert res.degree()==14 and sp.gcd(res,res.diff()*sp.Poly(u*c,z)).degree()==0
        vv=-c/u
        qx=sp.expand(sp.cancel(q.diff(x)/y).subs({x:eps})).subs({y**2:v})
        den=sp.fraction(sp.cancel(qx.subs({v:vv})))[0]
        assert sp.gcd(res,sp.Poly(den,z)).degree()==0
        kb=-eps/qx
        hh=sp.hessian(q,(y,z)).det().expand().subs({y**2:v,x:eps})
        reduced=[]
        for i,f in enumerate(rows):
            if i>=2:
                assert not f%K
                f=f//K
            num=sp.cancel(symbols(f).subs({x:eps,tau:1,k:kb/y})).subs({y**2:v})
            assert not num.has(y)
            reduced.append(num)
        dl,Y,t1,t2=reduced
        G=-Y/(2*dl)
        head=G**2+t1*G+t2
        for interval,n in res.intervals(eps=sp.Rational(1,10**12)):
            assert n==1
            if sign_at(vv,z,interval)<0:
                continue
            hits.append((eps,sign_at(z,z,interval),
                         *(sign_at(val.subs({v:vv}),z,interval) for val in (hh,dl,head))))
    assert hits==[(1,-1,1,-1,-1),(1,-1,1,-1,-1),(-1,1,-1,-1,-1)]
    print("63 sheets, three real. lambda,a,Hess2,L/tau,h signs",hits)


def special_a(eqs):
    rows=leads(eqs,(-6,4,0,2),[0,8,2,10])
    d=sp.Symbol("d")
    pol=-4*d**3+10*d**2-6*d+1
    m=d**3-2*d**2+d-sp.Rational(1,7)
    k=-2*d**2/(7*m)
    bb=(-d/k-m.diff(d))/pol.diff(d)

    def frac(expr):
        f,h=sp.fraction(sp.cancel(expr))
        return sp.factor(sp.rem(f*sp.invert(h,pol,d),pol,d))

    dl,Y,t1,t2=[frac(symbols(e.subs({6:1,20:1,34:1})).subs(
        {names[0]:k,names[3]:d,names[5]:bb})) for e in rows]
    G=frac(-Y/(2*dl))
    h=frac(G**2+(t1*G+t2)/k)
    assert frac(dl+20*d*d-45*d+18)==0
    assert frac(h-3*(2*d-1)*(610*d-181)/392)==0
    assert frac(k+4*(10*d*d-21*d+7))==0
    assert frac(bb+(2*d*d-5*d+1)/8)==0
    for root in (1+sp.sqrt(2)/2,1-sp.sqrt(2)/2):
        assert sp.simplify(h.subs({d:root}))>0
    print("9 sheets in three exceptional a-directions. Two have h positive.")


def ninth():
    return (-4*S[7]+2*S[9]*S[14]+2*S[10]*S[13]+2*S[11]*S[12]
            -3*S[11]*S[14]**2/2-3*S[12]*S[13]*S[14]-S[13]**3/2+5*S[13]*S[14]**3/4)


def special_l(eqs):
    def val(f,n):
        return ctx.from_dict({m:c for m,c in f.to_dict().items() if m[3]-m[0]==n}).subs({3:1})
    D,Y,h1,h2=eqs
    for f,n in zip(eqs,[0,2,1,2]):
        assert max(m[3]-m[0] for m in f.monoms())==n
    assert val(Y,2)==2*K*(4*a-S[14])*(4*b-S[13])
    sub=list(ctx.gens())
    sub[6]=S[14]/4
    sub[5]=S[13]/4
    sub[34]=K*(S[11]-3*S[13]*S[14]/4)
    assert (2*val(D,0)-R[15]).compose(*sub)==0
    assert val(h1,1)==-2*K
    assert (R[15]*val(h2,2)+2*K*val(Y,1)).compose(*sub)==K*K*ninth()/2
    print("lambda-axis: leading quadratic coefficient sign of tau times the ninth coefficient.")


def half_axis(U,original):
    # Solve for d=lambda/a^2,b,r15; u=1/a, K=k*u^3 and R_j=k*r_j.
    dL,Y,hh1,hh2=original
    def lift(f,power):
        out={}
        for m,c in f.to_dict().items():
            n=list(m)
            n[1]=3*m[0]-2*m[3]-m[6]+power
            n[6]=0
            n[0]+=sum(m[22:])
            assert n[1]>=0 and n[0]>=1
            n[0]-=1
            out[tuple(n)]=out.get(tuple(n),0)+c
        return ctx.from_dict(out)
    def coeff(f,i):
        return ctx.from_dict({(m[0],0,*m[2:]):c for m,c in f.to_dict().items() if m[1]==i})
    def trunc(f,i):
        return ctx.from_dict({m:c for m,c in f.to_dict().items() if m[1]<=i})
    v=lift(U,4)

    eqs=[v.derivative(5),v.derivative(3),4*v-u*v.derivative(1)+3*(v+K*v.derivative(0)-sum((R[i]*v.derivative(i+19) for i in range(3,16)),zero))]
    js=[3,5,34]
    values=[one/2,S[13]/8,S[13]/4]
    def sub(f,n):
        ans=zero
        for m,c in f.to_dict().items():
            if m[1]>n:continue
            mm=list(m)
            for i in js:mm[i]=0
            term=ctx.from_dict({tuple(mm):c})
            for i,val in zip(js,values):
                for jj in range(m[i]):
                    term=trunc(term*val,n)
            ans+=term
        return ans
    assert [[sub(z.derivative(i),0) for i in js] for z in eqs]==[[1,0,0],[S[13]/4,1,one/2],[-3*S[13]/8,0,one/2]]
    assert not any(sub(z,0) for z in eqs)
    N=3
    for j in range(1,N+1):
        ers=[coeff(sub(z,j),j) for z in eqs]
        x,y,z=ers
        c=2*z+3*S[13]*x/4
        values[0]-=u**j*x
        values[1]-=u**j*(y-S[13]*x/4-c/2)
        values[2]-=u**j*c
    assert not any(sub(z,N) for z in eqs)
    dl=sub(lift(dL,0),N)
    yy=sub(lift(Y,4),N)
    h1=sub(lift(hh1,1),N)
    h2=sub(lift(hh2,5),N)
    det=trunc(yy**2-2*dl*h1*yy+4*dl**2*h2,N)
    assert det==u**3*S[13]*ninth()/128
    print("d=1/2: three cancellations, then exactly S13 times the ninth coefficient /128.")

def witness(rows):
    from flint import fmpq_mat,fmpq
    tags=(30,29,28,26,27)
    ss={i:fmpq(1) for i in range(35)}
    ss[1]=ss[2]=fmpq(0)
    for eq,t0 in zip(rows,tags):
        ss[t0]-=eq.subs(ss).leading_coefficient()/eq.derivative(t0).subs(ss).leading_coefficient()
    assert not any(f.subs(ss) for f in rows) and L.subs(ss)==2
    mat=fmpq_mat([[f.derivative(j).subs(ss).leading_coefficient() for j in (0,3,4,5,6)] for f in rows])
    assert mat.det()==fmpq(-90221,64)
    print("Finite center with Jacobian",mat.det(),"tags",[ss[j] for j in tags])

if __name__=="__main__":
    rows=graph()
    phi=equations(rows)
    infinity(phi)
    zero_scale(phi)
    eqs=coefficients(rows,phi)
    first(eqs)
    middle(phi,eqs)
    special_a(eqs)
    special_l(eqs)
    half_axis(phi,eqs)
    witness(rows)
