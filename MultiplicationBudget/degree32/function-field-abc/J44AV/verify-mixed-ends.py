"""J44AV: mixed actual six-gate surface. No network or external files.
   python3 -B verify-mixed-ends.py --cross   (SymPy 1.14.0)
"""
import sys
import sympy as S
N=10**29
centres={1:[76768824353747593248719235115, -25602470605781302729597732116, -77013205775851805860944566392, 23698435094102777057773674900, 6331517462379485594839268358, -35259751278707020013244359989, 21673230330535184163541450786, 39122201028739738670475755872, 35866038441300474894880904582, 32466968102829524290960537788, -161713183352239532739757994302, -82555226216840922161027946778, -7904912800636965372261477617, -38443047055141090340012897248, 129278366962742527739724760741, -3874832578964568749375537899, 55190399582054427486332152774, 23086758296667433183123678384, 15203939781572432020000255740, 10560316580740169919694993911, 5008489485973043222245019843, 46034493185883812429634585640, -102792275179018020996811470384, 256892962423255314389648211053, -5347959689143116220515368065, -5682635553020592274089264416, -1943762346695813318233394861, -2617714770457914795944803771],-1:[96918052321092344718940746552, -41583957105661072179599692755, -50263513561635868185552910805, -43408386032058110720247144827, -18769713302922576282620519711, 4473907470576566243628797435, -11527390256294497871727073494, -152933706110251466032443394, -161575485469689644179304409213, -31502039670645175464610243052, -25982815373090252170397890649, 56968500484276498629947572265, 966377623357560590328138774, -6816846435145778161237565203, 1458601047365412601770802733, 786767026861736044576284394, 4080468509086752883631031866, -5524641950223215062360605549, 13570833186734619787051274239, 5410074482936802214846903216, -6592145889914659530278142158, 43774908597239847617150723, 816178287953723481627964029, -1871492665940273432943404642, -5240963136951348956921787956, 3256896234166002910642995266, 746303858850500544765265745, -337391337342009730590579215]}
# Exact integer evaluation, input z/N; output multiplied by N**6.
def add(x,*v):
    return [sum(t) for t in zip(x,*v)]
def sc(x,t):
    return [a*t for a in x]
def conv(x,y):
    z=[0]*37
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y[:37-i]):
                z[i+j]+=a*b
    return z
def base(d):
    z=[0]*37
    for i,v in d.items():z[i]=v
    return z
def eval6(z,eps):
    a,b,c,p,q,d,e,f=z[:8]
    D=base({8:N,6:a,5:b,3:c})
    t7=N*c+a*q+b*p-2*a*b
    T=base({12:N*N,10:N*p,9:N*q,7:t7,6:N*d,5:N*e,3:N*f})
    h=N*c-a*(q-b)-b*(p-a)+2*(p-a)*(q-b)
    def E(j):
        return base({4:z[j],2:z[j+1],1:z[j+2]})
    K1,K2,K3=[add(T,sc(D,z[i]),sc(E(i+1),N)) for i in (8,12,16)]
    v=sc(add(K3,base({0:N*z[20]})),eps)
    Q=add(conv(K1,K2),sc(T,z[21]*N),sc(D,z[22]*N*N),sc(E(23),N**3))
    YY=add(conv(v,Q),sc(T,z[26]*N**3),sc(D,z[27]*N**4))
    assert YY[36]==eps*N**6 and YY[35]==0
    assert YY[34]==3*p*eps*N**5 and YY[33]==3*q*eps*N**5
    assert YY[31]==eps*(3*t7+6*p*q)*N**4
    YY[32]-=N**6
    return S.Matrix([YY[i] for i in [3]+list(range(5,31))+[32]]),h,YY[31]
def deriv60(z,eps):
    # Central differences exact through degree six. Matrix is 60*N**6 times J.
    out=[]
    for i in range(28):
        col=S.zeros(28,1)
        for b,c in [(1,45),(2,-9),(3,1)]:
            p=z[:];p[i]+=b*N
            q=z[:];q[i]-=b*N
            col+=c*(eval6(p,eps)[0]-eval6(q,eps)[0])
        out.append(col)
    return S.Matrix.hstack(*out)
def norm(J):
    return max(sum(abs(a) for a in J.row(i)) for i in range(J.rows))
for eps,z in centres.items():
    assert len(z)==28 and max(map(abs,z))<3*N and abs(z[0])*2>N
    b,h,y31=eval6(z,eps)
    assert -2*N*N<h<-N*N and -2*N**6<y31<-N**6
    assert 10**27*norm(b)<N**6
    J=deriv60(z,eps)
    assert S.sign(J.det(method="domain-ge"))==eps
    B=J.inv(method="DM")*(60*N**6)
    assert norm(B)<600
    assert 509<norm(B)<510 if eps==1 else 239<norm(B)<240
    print("kappa =",eps,"|b| < 10^-27, |invJ| <",(510 if eps==1 else 240),
          "h,raw31 in (-2,-1), 2*|A|>1")
r=S.Rational(1,10**17)
assert ((153**2+420)*157+408+1)<4*10**6
assert 600*6*4*10**6*r< S.Rational(1,10**6)
assert 600*(S.Rational(1,10**27)+S.Rational(1,10**22))<r/2
print("both contraction boxes: 10^-17, entire RHS balls: 10^-22")
if "--cross" not in sys.argv:sys.exit(0)
x=S.symbols("x")
def chart(z,kap):
    a,b,c,p,q,d,e,f=z[:8]
    D=x**8+a*x**6+b*x**5+c*x**3
    t7=c+a*q+b*p-2*a*b
    T=x**12+p*x**10+q*x**9+t7*x**7+d*x**6+e*x**5+f*x**3
    h=c-a*(q-b)-b*(p-a)+2*(p-a)*(q-b)
    def U(v):
        return v[0]*x**4+v[1]*x**2+v[2]*x
    K1,K2,V0=[T+z[i]*D+U(z[i+1:i+4]) for i in (8,12,16)]
    v=kap*(V0+z[20])
    Q=K1*K2+z[21]*T+z[22]*D+U(z[23:26])
    R=z[26]*T+z[27]*D
    # over QQ for fast exact arithmetic
    J=S.Poly(v,x)*S.Poly(Q,x)+S.Poly(R,x)
    assert J.nth(36)==kap and J.nth(35)==0 and J.nth(34)==kap*3*p and J.nth(33)==kap*3*q
    assert J.nth(31)==kap*(3*t7+6*p*q)
    return S.Matrix([J.nth(i)-int(i==32) for i in [3]+list(range(5,31))+[32]]),h,J.nth(31)

for eps,z in centres.items():
    # Independent polynomial-ring evaluation and one direction sampled off-centre.
    for i in (0,1):
        zz=[v+i*(j+2)*N for j,v in enumerate(z)]
        a,b,c=eval6(zz,eps)
        w,hh,y31=chart([S.Rational(v,N) for v in zz],eps)
        assert a==w*N**6 and b==hh*N**2 and c==y31*N**6
alpha,beta,b1,b2,nu,dd,p,q,t7=S.symbols("alpha beta b1 b2 nu dd p q t7")
L=lambda a,b:a*x**12+a*p*x**10+a*q*x**9+b*x**8+a*t7*x**7
Z=S.Poly(S.expand(L(alpha,b1)*L(beta,b2)*L(nu,dd)),x)
lam=alpha*beta
eta=alpha*b2+beta*b1+p*p*lam
assert Z.nth(36)==nu*lam
assert S.expand(Z.nth(32)-nu*eta-(dd+2*p*p*nu)*lam)==0
assert S.expand(Z.nth(31)-(3*t7+6*p*q)*lam*nu)==0
print("direct QQ expansion, trilinear top 32, signed 31: OK")
