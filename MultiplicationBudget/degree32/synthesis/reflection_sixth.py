"""Even high head with F a unit and D10 negligible. Physical X, ascending.
Only Y30,Y29,Y28,Y27,Y26,Y25 can enter the indicated weighted jets.
"""
from quarter_jet import add,mul,scale,div
from flint import fmpq_mpoly_ctx,fmpq
from math import comb
ctx=fmpq_mpoly_ctx.get(('a','b','d','f','g','x','t','u','c','w','y','n','m','p','q'))
a,b,d,f,g,x,t,u,c,w,y,n,m,p,q=ctx.gens()
Z=ctx.constant(0);O=ctx.constant(1)
def minus(P,Q):return add(P,scale(Q,-1))
def quo(A,B):return div(A,B)[0]
def rem(A,B):return div(A,B)[1]
Y=[Z]*32+[O];Y[29]=w; Y[30]=y; Y[27]=n; Y[28]=m; Y[25]=p; Y[26]=q
def build():
    T=[Z,Z,Z,Z,Z,Z,Z,-2*a*b+a*w+b*y-2*w*y/3+n/3,d,b,a,Z,O]
    V=quo(Y,mul(T,T));W=quo(T,V);L=rem(T,V)
    T[6]=(f-L[6])/3
    V=quo(Y,mul(T,T));W=quo(T,V);L=rem(T,V)
    T[5]=(g-L[5])/3
    V=quo(Y,mul(T,T));W=quo(T,V);L=rem(T,V)
    A=V[6];B=V[5];C=V[4];k=W[2];l=W[1]
    U=[Z,B-l,A-k,Z,O]
    h=V[3]-A*l-B*k+2*k*l
    assert (A,B,k,l)==(-2*a+y,w-2*b,3*a-y,3*b-w)
    assert L[5:]==[g,f,Z]
    P=quo(minus(Y,mul(V,mul(T,T))),T)
    T[3]=(P[11]-x*h)/2;T[2]=P[10]/2;T[1]=(P[9]-A*P[11])/2
    L=rem(T,V);P=quo(minus(Y,mul(V,mul(T,T))),T)
    assert P[10]==0 and P[9]==A*P[11] and P[11]==x*h
    # shift
    D=add(T,scale(W,t),[c,x*g/2,x*f/2])
    Vs=quo(Y,mul(D,D))
    assert Vs==add(V,[-2*t])
    C8=minus(Vs,add(scale(U,x),[u-2*t]))
    Q,R=div(Y,D)
    Dp,S=div(Q,C8)
    assert Dp[8]==D[8]+x
    H=minus(minus(Dp,D),scale(C8,x))
    assert all(not H[i] for i in [11,10,9,8,7,6,5])
    def pi(Y0,i):return Y0[i]-Y0[8]*(C8+[Z]*3)[i]
    assert H[3]==0
    return T,V,W,L,P,D,C8,Q,Dp,S,[pi(R,i) for i in (11,10,9,7,6,5,3)]


T,V,W,L,P,DD,C8,Q,Dp,S,R=build()
A,B,k,l=V[6],V[5],W[2],W[1]
K = A-2*k
h = V[3]-A*l-B*k+2*k*l
J0 = L[3]-k*g-l*f
r11,r10,r9,r7,r6,r5,r3 = R
r9p = r9-A*r11
r7p = r7-A*r9p-B*r10-V[4]*r11
q9 = f*r9p-g*r10
q7 = f*r7p-J0*r10+f*c*S[7]
assert q9.derivative(8)==q7.derivative(8)==0
assert K==3*y-8*a and B-2*l==3*w-8*b
assert 24*h-15*K*(B-2*l)==8*n-7*y*w
assert not (J0+P[11]/2).derivative(5)
N = V[4]*P[11]-P[7]
assert N.derivative(5)==0

odd_slots=(1,4,9,11,13)
def odd(poly):
    return sum(ctx.gen(i)*poly.derivative(i).subs({j:0 for j in odd_slots})
               for i in odd_slots)


def even(poly):
    return poly.subs({j:0 for j in odd_slots})


def base(poly):
    return poly.subs({0:0,3:1,10:0,11:0,12:0,13:0,14:0})


def bounded_start():
    assert base(even(S[6]))==2*d**2+5*d*x+u+7*x**2/6
    assert base(odd(S[7]))==2*g/3
    assert base(odd(S[5])).subs({4:0}) == (
        (3*w-8*b)*(5*d**3+15*d**2*x/2+5*d*x**2+x**3)+(5*b-2*w)/3)
    assert (base(odd(S[3])).subs({4:0})-(3*b-w)*base(even(S[6]))) == (
        (3*w-8*b)*(30*d**2+30*d*x+7*x**2)/6)
    assert base(odd(q7)).subs({1:fmpq(2,5),2:0,4:0,5:0,9:1})==-t**2/5
    print('Bounded alpha: only the 2/5 direction survives the first odd layer.')


# In odd rows divide by w and use b=2/5+b, g=g in the resulting ratios.
weights=(2,3,1,0,4,1,2,2,0,0,2,2,4,4,6)
def jet(poly, order):
    out = {}
    for m0,co in poly.subs({3:1,9:1}).to_dict().items():
        for j in range(int(m0[1])+1):
            mon=list(m0)
            mon[1]=j
            mon=tuple(mon)
            if sum(i*j for i,j in zip(mon,weights))<=order:
                out[mon]=out.get(mon,0)+co*comb(int(m0[1]),j)*fmpq(2,5)**(int(m0[1])-j)
    return ctx.from_dict(out)


def bounded_finish():
    E6 = even(S[6])
    C3 = odd(S[3])-E6/5
    assert 6*jet(E6,2)==-2*a+12*d**2+30*d*x+6*u+7*x**2
    assert 45*jet(odd(S[3]),2)==-18*a-27*d**2-5*n+9*u+10*y
    assert jet(odd(S[5]),2)==0 and jet(odd(S[5]),3).derivative(1)==O*5/3
    assert jet(odd(S[5]),3).subs({2:0,5:0})==5*b/3
    assert jet(odd(S[7]),3)==0
    assert 6*jet(odd(S[7]),4).subs({2:0,5:0})==4*g
    assert 540*jet(odd(q9)+C3/9,2)==30*d**2-60*d*x-41*x**2
    assert 405*jet(odd(q7),4).subs({2:0,5:0}) == (
        -21*a**2-5*a*n+162*a*t+10*a*y+20*g-4*m+45*n*t-5*n*y+5*p-81*t**2-90*t*y+5*y**2)
    print('Bounded alpha: quadratic obstruction 2130 and the order-four equation.')


def pole_start():
    z0=base(odd(N))
    assert z0==-2*g/3
    # q9 is at most affine in t. Its leading x^2 slope is evaluated at K=0.
    assert not q9.derivative(6).derivative(6)
    assert q9.derivative(6).derivative(5)==f**2*h
    slope = base(odd(q9.derivative(6)))
    quad = base(odd(q9.derivative(5).derivative(5)))/2
    assert slope==40*b*d**3-5*b/3-15*d**3*w+2*w/3
    assert quad==-(3*b-w)/4
    assert slope.subs({1:fmpq(3,8),9:1})==fmpq(1,24)
    assert not q9.derivative(5).derivative(5).derivative(5)
    print('Pole of alpha: the two slopes force t/alpha^2 -> 3/4 on the w chart.')


def deep(poly,weight):
    # Substitute a=e*a, g/w=e*g, b/w=(3-e^2*b)/8, n/w=e^3*n, y=e^3*y,
    # t=e^-2*t, c=e^-3*c, x=e^-1. Keep through order 3, after scaling.
    out={}
    for m0,co in poly.subs({3:1,9:1,12:0,13:0,14:0}).to_dict().items():
        for j in range(int(m0[1])+1):
            degree = weight+m0[0]+2*j+m0[4]-m0[5]-2*m0[6]-3*m0[8]+3*(m0[10]+m0[11])
            if degree>3:
                continue
            mon=list(m0)
            mon[1],mon[5]=j,0
            key=(int(degree),tuple(mon))
            out[key]=out.get(key,0)+co*comb(int(m0[1]),j)*fmpq(3,8)**(int(m0[1])-j)*fmpq(-1,8)**j
    assert all(i>=2 or coef==0 for (i,mon),coef in out.items())
    return [ctx.from_dict({m:v for (i,m),v in out.items() if i==j}) for j in (2,3)]


def pole_finish():
    X2,X3=deep(odd(S[5])-g*even(S[6]),3)
    R2,R3=deep(odd(r5)-g*even(r6),6)
    assert X2==b+8*a*g
    assert R2==t**3*X2
    assert 24*X3==60*a**2+960*a*g*d+120*b*d-1
    assert 24*R3==6*a*c+18*a*t**2+c+3*t
    chart={0:fmpq(-1,2),6:fmpq(3,4),8:fmpq(9,16)}
    assert X3.subs(chart)==5*d*(b-4*g)+O*7/12
    assert R3.subs(chart)==-7*t.subs(chart)**3/18
    print('Pole of alpha: after the common term the constants are 7/12 and -7/18.')


def pole_errors():
    # Use the general projected rows, with G/omega an independent variable z.
    import reflection_second_split as r
    from sympy import symbols, expand, Poly
    z = symbols("zeta")
    d,e,Y,T,Z0 = r.d,r.e,r.Y,r.T,r.z
    base = dict(r.base)
    base.update({r.G:r.omega*z,r.J:r.omega*(r.k*z+r.ls+e*T),
                 r.F:1,r.r:r.omega*z/(2*e)})
    base = {key: val.subs(r.F,1) if hasattr(val,'subs') else val for key,val in base.items()}
    def norm(p):
        return expand(p.subs(base,simultaneous=True))
    R10 = norm(r.h10/r.t**2)
    N5 = norm(r.R5/(r.omega*r.t**3))
    N6 = norm(r.h6/r.t**3)
    N7 = norm(r.R7/(r.omega*r.t**2))
    for err in (R10-Z0+1-d**2*(r.omega**2*z**2-r.k)/4,
                N5-r.L+(3*d/2+2*e*Z0)*z,
                N6-r.KK+3*d/2+2*e*Z0,
                N7-r.KK*z-r.L-Y-e*(Z0-1)*T+2*d*z):
        Poly(expand(err/(d*e)),d,e,r.omega,domain='EX')
    assert not expand(norm(r.h11/(r.omega*r.t))-d*z/(2*e)+Z0*Y/d-T-r.k*Y*d/2)
    print('Pole of alpha: five estimates with independent z=G/omega, including z=0.')


if __name__=='__main__':
    bounded_start()
    bounded_finish()
    pole_start()
    pole_errors()
    pole_finish()
