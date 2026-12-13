"""J44M. One critical potential for the full A,B,C inverses.
python-flint 0.9.0; --cross compares the original three ordered maps.
"""
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as Mat,fmpq_mpoly_ctx as Ctx
import sys
if not __debug__:raise RuntimeError("enable assertions")
if '--cross' in sys.argv:import a_orientation as ao,tail_signs as old
X=P([0,1]);O=X**0;Z=0*X;E=[O,X,X**2,X**4]
def eps(F):return sum((F[i]*X**i for i in [0,1,2,4]),Z)
def pi(F,D):return sum((F[i]-D[i]*F[8])*X**i for i in [6,5,3])
def res(F,G):return (F%G)[G.degree()-1]
def bare(F):return F-F[0]
def sqrtpos(F):
    m=F.degree()//2; f=X**m
    for i in reversed(range(m)):f+=(F-f*f)[m+i]*X**i/2
    assert (F-f*f).degree()<m
    return f
def frame(F):
    n=F.degree()
    return [X**i for i in range(n) if n-i not in [1,2,3,5]]
def vec(F):return [F[j] for j in (8,6,5,3)]
def th(F):
    # [X^(-j)]log(F/X^n), j=9,7,6,4 using the logarithmic derivative
    n=F.degree();L=X*F.derivative()-n*F
    return [-res(L*X**(j-1),F)/j for j in (9,7,6,4)]
def common(F,Y,D,angles):
    n=F.degree();V=frame(F)
    assert n in [8,12,16] and not F[n-1]
    assert all(not res(i*j,F) for i in E for j in V)
    assert Mat([[res(i*X**d,F) for i in V] for d in range(n)]).rank()==n-4
    d0=vec(D)
    for i in V:
        dt=[res(i*X**j,F) for j in (8,6,5,3)]
        assert [a-b for a,b in zip(th(F+i),th(F))]==dt
        assert sum(a*b for a,b in zip(d0,dt))==res(D*i,F)
        assert res(Y*i,F)==sum(c*res(G*i,F) for c,G in angles)
def raw(s,typ):
    if typ=='A':
        A,B,ch,d,f,t6,t5,t3,a,b,om,g,v8,v6,v5,v4,v3,v2,v1,v0,q,j,h4,h2,h1,r,k=s
        D=X**8+A*X**6+B*X**5+ch*X**3
        T=X**12+d*X**10+f*X**9+(ch+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
        e=X**4+a*X**2+b*X
        M=(T+om*D)*e+g*T+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
        U=q*T+j*D+h4*X**4+h2*X**2+h1*X
        Y=M*M-U*U+r*T+k*D
    else:
        A,B,c4,ch,c2,c1,c0,d,f=s[:9]
        D=X**8+A*X**6+B*X**5+ch*X**3+c4*X**4+c2*X**2+c1*X+c0
        M=X**12+d*X**10+f*X**9+(ch+A*f+B*d-2*A*B)*X**7
        M+=sum(t*X**i for t,i in zip(s[9:17],(8,6,5,4,3,2,1,0)))
        q=s[17];U=q*D+s[18]*X**4+s[19]*X**2+s[20]*X
        V=s[22]*X**4+s[23]*X**2+s[24]*X+s[25]
        if typ=='B':
            U+=s[21];Y=D*(M*M-U*U)+V*(M+U)+s[26]*D
        else:Y=D*(M*M-U*U+s[21]*D+V)+s[26]*M
    if '--cross' in sys.argv:
        if typ=='A':
            y=ao.ordered([ao.QQ(int(t.p),int(t.q)) for t in s]+[ao.QQ(0)]*4)[0]
            F=P([Q(t.numerator,t.denominator) for t in y])
        else:F=P((old.b_output if typ=='B' else lambda x:old.output(x,-1))(s+[Q(0)]*4))
        assert Y==F
    L=X**4+(d-A)*X**2+(f-B)*X;h=res(D,L)
    if typ=='A':
        F=M+U;S=sqrtpos(Y);W=F-S
        Q0=Y//F;T0=(F-Q0)/(2*q);D0=T0//L;G=F-T0*e
        assert T0==U/q and D0-eps(D0)==D and not G[11]
        assert all((G-G[12]*T0-(om-j/q)*(D0*e-T0))[i]==0 for i in [10,9,7])
        assert (M-S).degree()<=8 and not (M-S)[7] and not res(Y,F)
        assert res(W**2,S*L)==q*q*res(D0,e)
        assert [f-s for f,s in zip(th(F),th(S))]==[2*q*a*b,-q*b,-q*a,q]
        for i in frame(F):
            assert -res(Y*i,F**2)==2*q*res(T0*i,F)
            assert res(W*i,S*L)==q*res(D0*i,F)
        common(F,Y,D0,[(r,T0),(k-r*j/q,D0)])
    elif typ=='B':
        F=M+U;Q0=Y//F;al=-2*q
        assert res(Y,F**2)==al*h
        D0=bare(Y//F**2)-al*(X**4+(2*A-d)*X**2+(2*B-f)*X)
        assert D0==bare(D)
        G=Q0-D0*F-al*D0**2
        assert not G[11] and G.degree()<=12
        R=G-G[12]*F;R-=D0*(R[10]*X**2+R[9]*X)
        assert not R[7] and pi(R,D0)==-2*s[18]*pi(D0*L-F,D0)
        for i in frame(F):assert res(Y*i,F**3)==res(D0*i,F)
        common(F,Y,D0,[(s[26],D0)])
    else:
        F=D;Q0=Y//D;K=q*q
        T=sqrtpos(Q0);N=sqrtpos(Q0+K*D**2)
        assert (T*T-Q0)[11]==h*K and N==bare(M)+N[0]
        assert not (Q0+K*D**2-N**2)[11]
        assert M-T==eps(M-T)
        for i in frame(F):assert res(T*i,D)==res(M*i,D)
        common(F,Y,D,[(s[26],M)])
        N=bare(N);G=Q0+K*D**2-N**2
        z=s[18];e=U-q*D-z*L
        assert M[0]==G[12]/2+q*z
        assert [2*q*e[i] for i in [2,1]]==[d*G[12]-G[10],f*G[12]-G[9]]
        def ctest(y):return Q0-(N+G[12]/2+q*y)**2+(q*D+e+y*L)**2
        assert ctest(z)[7]==ctest(z+1)[7]==0 and not pi(ctest(z),D)
        assert pi(ctest(1)+ctest(-1)-2*ctest(0),D)==2*pi(L**2,D)
for key in 'ABC':
    for i in range(10):
        vals=[Q(3*j*j-2*i*j+7*i-2,5+i%3) for j in range(1,28)]
        if key!='A' and i%3==0:vals[17]=Q(0)
        if key!='A' and i%4==0:
            A,B=vals[0:2];k=vals[7]-A;l=vals[8]-B
            vals[3]=A*l+B*k-2*k*l
        raw(vals,key)
print('Common differential, low log slots, all three critical constraints and high tests passed.')
if '--cross' in sys.argv:print('Original A/B/C: 30 exact readbacks, all 33 coefficients; B/C include h=0 and q=0.')
# Unspecialized four low log coordinates and split polar form.
ctx=Ctx.get('q r s t x y z k l a b A B'.split(),ordering='lex')
q,r,s,t,x,y,z,k,l,a,b,A,B=ctx.gens()
P=2*q*t+2*r*s-2*q*((x+k)*s+(y+l)*r)+q*q*(2*(x+k)*(y+l)-z-x*l-y*k)
U=[t-x*s-y*r+(2*x*y-z)*q,s-y*q,r-x*q,q]
# q D coefficients are obtained by dividing the four high differences by L.
Dq=[q,r-k*q,s-l*q,t-k*s-l*r+2*k*l*q]
for j in range(4):assert P.derivative(j)/2==sum(F.derivative(j)*G for F,G in zip(U,Dq))
d=x-a;f=y-b;g=z-a*f-b*d
V=[i.compose(q,q*d,q*f,q*g,x,y,z,k,l,a,b,A,B) for i in U]
assert V==[2*q*a*b,-q*b,-q*a,q]
cA=g-A*f-B*d+2*A*B;cBC=5*A*B/2-A*y-B*x+2*z/3
h0=z-3*x*b-3*y*a+12*a*b
assert cA-cBC==h0/3-(A-2*a)*(B-2*b)/2
assert (cBC-2*a*b).compose(q,r,s,t,x,y,z,k,l,a,b,2*a,2*b)==2*h0/3
print('Unspecialized: split polar form, A rank-one cone and its incidence with the B/C slope quadric passed.')
