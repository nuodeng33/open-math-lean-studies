"""Exact Newton support and two incompatible terminal angular systems at B=0."""
from flint import fmpq_mpoly_ctx
from quartic_scale_jet import div_monic_z, coeff

def model():
    R=fmpq_mpoly_ctx.get(('z','p','r','g','v','A','B','Y30','Y29','Y27','H6','H5','H3'))
    z,p,r,g,v,A,B,S,T,H,h6,h5,h3=R.gens();o=R.constant(1)
    k=(S-3*A)/2;l=(T-3*B)/2
    d10=A+k;d9=B+l;chi=(H-4*A*d9-4*B*d10+4*A*B-2*d10*d9)/3;d7=chi+A*l+B*k
    d=z**3+p*z**2+r*z+1
    q,re=div_monic_z(R,z**8,d);beta=coeff(R,re,0,2)
    ev=d10*z*z+h6*p*z+k*r+g
    od=d9*z*z+h5*p*z+l*r+v
    mix=d7*z+h3*p
    qe,ee=div_monic_z(R,S*z**7-ev*q,d);qo,eo=div_monic_z(R,T*z**7-od*q,d)
    _,em=div_monic_z(R,H*z**6-mix*q-ev*qo-od*qe,d)
    rows=[coeff(R,ee,0,1)-A*beta,coeff(R,eo,0,1)-B*beta,coeff(R,eo,0,2),
          coeff(R,em,0,0)-chi*beta,coeff(R,em,0,1),coeff(R,em,0,2)]
    return R,rows

def regular_inner():
    from flint import fmpq
    R,rows=model()
    z,p,r,g,j,A,B,S,T,H,h6,h5,h3=R.gens()
    sub={1:0,2:0,4:0,6:0}
    assert rows[0].derivative(1).subs(sub)==-4*g
    assert rows[0].derivative(2).derivative(2).subs(sub)==-6*g
    assert rows[3].derivative(1).subs(sub)==2*g*T-4*g*h5
    assert rows[3].derivative(2).derivative(2).subs(sub)==-3*g*T
    assert rows[1].derivative(1).derivative(2).subs(sub)==-6*h5
    assert rows[1].derivative(2).derivative(2).derivative(2).subs(sub)==-6*T
    assert rows[2].subs({1:0})==2*j
    assert rows[4].subs({1:0})==2*(B*g+A*j)
    assert all(f.derivative(1).subs(sub)==0 for f in (rows[2],rows[4]))
    assert rows[2].derivative(1).derivative(1).subs(sub)/2==3*T-6*h5
    assert rows[2].derivative(1).derivative(2).derivative(2).subs(sub)/2==-3*h5
    assert rows[0].derivative(1).derivative(2).subs(sub)==6*A-6*h6
    assert rows[0].derivative(2).derivative(2).derivative(2).subs(sub)/6==4*A-S
    assert rows[3].derivative(1).derivative(2).subs(sub)==-6*A*T+3*A*h5-S*h5-T*h6+2*H-4*h3
    assert rows[3].derivative(2).derivative(2).derivative(2).subs(sub)/6==A*T-2*S*T/3+H/3
    print("The leading native even, odd and mixed coefficients at B=0 match the two angular reductions.")


def native_support(include_tenth=False):
    C=fmpq_mpoly_ctx.get(('e','p','r','g','v','B','A','S','T','H','h6','h5','h3','J28','J26','J25','J24','J23','J22','J21','J20','J19','J18','J17','J16','J15','J14','J13','J12','J11','J9','J8','J7','J6','J5','J4','J3'))
    e,p,r,g,v,B,A,S,T,H,F,G,I,*target=C.gens();zero,one=C.constant(0),C.constant(1)
    k=(S-3*A)/2;l=(T-3*B)/2
    d10=A+k;d9=B+l;chi=(H-4*A*d9-4*B*d10+4*A*B-2*d10*d9)/3;d7=chi+A*l+B*k
    Y={32:one,30:S,29:T,27:H,**dict(zip([28,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,9,8,7,6,5,4,3],target))}
    # descending coefficients carry the power in epsilon
    D=[one,zero,d10*e**2,d9*e**3,p,d7*e**5,p*F*e**2,p*G*e**3,r,p*I*e**5,(g+k*r)*e**2,(v+l*r)*e**3,one]
    Y0=[Y.get(j,zero)*e**(32-j) for j in range(33)]
    for j in range(32,11,-1):
        for k in range(2,13):
            Y0[j-k]-=Y0[j]*D[k]
    for j,h,powr in ((6,A,2),(5,B,3),(3,chi,5)):
        Y0[j]-=Y0[8]*h*e**powr
    rows=[]
    slots=[(6,2),(5,3),(9,3),(3,5),(7,5),(11,5)]
    if include_tenth:slots.append((10,2))
    for j,d in slots:
        f=Y0[j]/(e**d); out={}
        for mon,val in f.to_dict().items():
            n=mon[0];assert n%4==0
            key=(n//4,*mon[1:])
            out[key]=val
        rows.append(C.from_dict(out))
    return C,rows

from functools import lru_cache


@lru_cache(None)
def prove_weight(c,diff):
    from fractions import Fraction
    from scipy.optimize import linprog
    import numpy as np
    # Exact Farkas identity. LP only proposes the coefficients.
    weights=[row for row,strict in c]
    strict=[int(v) for _,v in c]
    sol=linprog([1]*len(c),A_eq=np.array(weights).T,b_eq=diff,
                A_ub=[[-n for n in strict]],b_ub=[-1/100],method='highs')
    assert sol.success,(c,diff)
    x=[Fraction(float(n)).limit_denominator(100_000) for n in sol.x]
    assert min(x)>=0 and sum(n*v for n,v in zip(x,strict))>0
    assert all(sum(x[i]*weights[i][j] for i in range(len(c)))==diff[j] for j in range(6)),(c,diff,x,sol.x)


def support():
    ctx,rows=native_support()
    _,_,_,_,_,_,_,_,T,*_=ctx.gens()
    test={m[6:]:v for m,v in rows[2].to_dict().items() if m[:6]==(1,0,0,2,0,0)}
    assert ctx.from_dict({(0,)*6+m:v for m,v in test.items()})==-T/2
    s=[{tuple(map(int,mon[:6])) for mon in f.to_dict()} for f in rows]
    # Coordinates are v(1/L),v(p),v(r),v(g),v(j),v(B).
    # The last entry in a condition states whether it is strict.
    H=(1,0,0,0,0,0);P=(0,1,0,0,0,0);R=(0,0,1,0,0,0)
    G=(0,0,0,1,0,0);J=(0,0,0,0,1,0);B=(0,0,0,0,0,1)
    def plus(*x):return tuple(map(sum,zip(*x)))
    def neg(x):return tuple(-i for i in x)
    def sub(x,y):return plus(x,neg(y))
    def mult(n,x):return tuple(n*i for i in x)
    def check(n,baseline,keep,conditions):
        for mon in s[n]-set(keep):
            prove_weight(tuple(conditions),sub(mon,baseline))
    base=[(sub(H,P),True),(P,True),(R,True),(sub(P,G),True),(plus(H,G,G),True),(sub(J,P),True),(B,True)]
    I=base+[(sub(R,G),True)];II=base+[(sub(G,R),False)]
    gp=plus(G,P);grr=plus(G,R,R); pr=plus(P,R);rrr=mult(3,R)
    eq=[(sub(P,plus(R,R)),False),(sub(plus(R,R),P),False)]
    for low,other in ((gp,grr),(grr,gp)):
        check(0,low,[gp,grr],I+[(sub(other,low),False)])
    I2=I+eq+[(sub(J,plus(P,P)),False)]
    check(3,gp,[gp,grr],I2)
    hg2=plus(H,G,G)
    check(2,hg2,[hg2],I2+[(sub(plus(P,P),hg2),True)])
    check(1,pr,[pr,rrr],I2+[(sub(hg2,plus(P,P)),False)])
    for low,other in ((pr,rrr),(rrr,pr)):
        check(1,low,[pr,rrr],II+[(sub(other,low),False)])
    for n in (0,3):
        check(n,rrr,[gp,grr,pr,rrr],II+eq)
    check(2,J,[J],II+eq+[(sub(plus(P,P),J),True)])
    check(2,plus(P,P),[J,plus(P,P),plus(P,R,R)],II+eq+[(sub(J,plus(P,P)),False)])
    print("All strict relative-order reductions have exact nonnegative rational certificates.")

def terminal():
    from flint import fmpq, fmpq_poly
    R=fmpq_mpoly_ctx.get(('s','P','eta','rho','U','V','m'))
    s,P,eta,rho,U,V,m=R.gens();one=R.constant(1);zero=R.constant(0)
    a=rho*U;b=eta*V;Q=-b/2;S=8*P;T=8*Q
    W=8*U*V/3-30*a*b;H=W+56*P*Q
    A=2*P+a;k=P-3*a/2;l=Q-3*b/2;chi=W/3+5*a*b/2+Q*A-2*P*Q
    Cr=[one,zero,A,zero,s,chi,(A-k-2*U/3)*s,(-l-2*V/3)*s]+[zero]*10
    Y=[one,zero,S,T,zero,H]+[zero]*27
    ratio=[];rr=[]
    for n in range(13):
        ratio.append(Y[n]-sum((ratio[n-j]*Cr[j] for j in range(1,n+1)),zero))
        rr.append((ratio[n]-sum((rr[j]*rr[n-j] for j in range(1,n)),zero))/2 if n else one)
    def slot(f,degree):
        return R.from_dict({(0,)+e[1:]:v for e,v in f.to_dict().items() if e[0]==degree})
    def div(f,g):
        f=f[:];q=[zero]*(len(f)-len(g)+1)
        for n in reversed(range(len(q))):
            q[n]=f[n+len(g)-1]
            for j,t in enumerate(g):f[n+j]-=q[n]*t
        return q,f[:len(g)-1]
    D=rr[::-1];QQ,E=div(Y[::-1],D);VV,J=div(QQ,D);M,L=div(D,VV)
    MJ=[sum((h*J[n-i] for i,h in enumerate(M) if 0<=n-i<len(J)),zero) for n in range(len(M)+len(J)-1)]
    assert not any(slot(f,2) for f in [J[9],J[10],div(MJ,D)[1][11]])
    assert slot(D[1]-l*D[4],2)==-3*T/8-V/2
    F,G,I=(-2*slot(rr[n],1) for n in (6,7,9))
    assert F==A-2*U/3 and G==-2*V/3
    K=-eta
    eq6=4*a-3*m+(6*A-6*F-4*m)*K
    eq3=(6*A*T-4*S*T+2*H)/6-3*T*m/2+K*(-6*A*T+3*A*G-S*G-T*F+2*H-4*I+(2*T-4*G)*m)
    assert eq6==4*U*(rho-eta)+(4*eta-3)*m
    exact=36*U*eta**2-36*U*eta*rho-24*U*eta+4*U+36*eta*eta*m+15*eta*m
    assert 9*eq3==2*V*exact
    sq=9*m*m+80*U**2*eta**2*(rho-eta)
    d=9*(1-2*eta);num=(one/3-eta)*d+1
    def substitute(f):
        n=f.degrees()[3]
        return sum((R.from_dict({e[:3]+(0,)+e[4:]:v})*num**e[3]*d**(n-e[3]) for e,v in f.to_dict().items()),zero)
    h=substitute(eq6.resultant(exact,6))
    j=substitute(eq6.resultant(sq,6))
    poly1=(6*eta-1)*(144*eta**3-120*eta**2+46*eta-9)
    poly2=(3*eta-1)**2*(160*eta**5-320*eta**4+210*eta**3-81*eta**2+24*eta-4)
    def only_units(f,g):
        for fac in (U,d):
            while not f%fac:f=f//fac
        assert not f%g and (f//g).is_constant() and f
    only_units(h,poly1);only_units(j,poly2)
    assert poly1.gcd(poly2).is_constant()
    print('In the remaining chart both eta eliminants must vanish; their rational gcd is 1.')

if __name__=="__main__":
    regular_inner()
    support()
    terminal()
