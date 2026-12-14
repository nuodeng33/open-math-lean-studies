"""J44AW: exact checks of identities and rank/fibre alternatives.
    python3 -B verify-balanced-joint.py --cross
    SymPy 1.14.0. No external files.
"""
import sys
import sympy as S
X=S.symbols("X")
T,K,H,M,D,A,B,L,W,E,U=S.symbols("T K H M D A B L W E U")
x,y,z,s,b,d,r,t=S.symbols("x y z s b d r t")
def zero(q):
    assert S.expand(q)==0
def nrm2(P):
    return sum(a*a for a in S.Poly(P,X).all_coeffs())
def joint(T,K,H,M,D,b,x,y,z,s,R):
    W=M+b*K*H
    P=y*T+z*D
    Z=s*M*M+x*D*K*T+y*T*W+z*D*W+R
    AA=M*(s*M+P)+R
    BB=P*W+R
    CC=D*(x*K*T+z*W)+R
    return Z,AA,BB,CC,x*D*K*T,b*P*K*H,s*M*M,y*T*W
Z,AA,BB,CC,A1,A2,G,G2=joint(T,K,H,M,D,b,x,y,z,s,r)
zero(Z-AA-A1-A2);zero(Z-BB-G-A1);zero(Z-CC-G-G2)
print("three deletion identities; complete arity, no quotient: OK")
# Top coefficients use the same physical H,T,K; K8 undetermined.
p,q,a,c,f,t7,k,l,chi,u,v=S.symbols("p q a c f t7 k l chi u v")
assert S.Matrix([[k-A,1,0],[l-B,0,1],[-chi,l,k]]).det().expand()==(-chi+A*l+B*k-2*k*l).expand()
j=S.symbols("j")
Ktop=1+p*j**2+q*j**3+u*j**4+t7*j**5
Ttop=Ktop-u*j**4
Dtop=d*(1+A*j**2+B*j**3+chi*j**5)+v*j**4
Wtop=b*Ktop*(1+A*j**2+B*j**3+chi*j**5)+a*j**4
Mtop=Ktop*(a+c*j**2+f*j**3)+v*j**4
top=S.Poly(s*Mtop**2+x*Dtop*Ktop*Ttop+y*Ttop*Wtop,j)
mu=x*d+y*b
zero(top.nth(0)-s*a*a-mu);zero(top.nth(1))
zero(top.nth(2)-2*s*a*(a*p+c)-mu*(2*p+A))
zero(top.nth(3)-2*s*a*(a*q+f)-mu*(2*q+B))
zero(top.nth(5)-2*s*(a*(a*t7+p*f+q*c)+(a*p+c)*(a*q+f))-
     mu*(2*t7+chi+2*p*q+2*A*q+2*B*p))
print("fourth determinant; exact slots 32,31,30,29,27: OK")
# (d,b) != 0. Along dx+by=1, 4dbxy <= 1; all real values
# with this bound occur. Including zero or negative db.
zero((d*x+b*y)**2-4*d*b*x*y-(d*x-b*y)**2)
alpha,beta,gamma,delta=S.symbols("alpha beta gamma delta",real=True)
psi=(alpha+S.I*beta)*(gamma+S.I*alpha)*(gamma+S.I*delta)
zero(psi*S.conjugate(psi)-(alpha**2+beta**2)*(gamma**2+alpha**2)*(gamma**2+delta**2))
zero((1+x*x)**2-4*x*x-(1-x*x)**2)
print("balanced factors, quadratic line test: OK")
if "--cross" not in sys.argv:sys.exit(0)
def row(i):
    def seq(j):
        return S.Rational((13*i*i+17*j*j+23*i*j+5*i+j+7)%47-23,7)
    A,B,chi,p,q,f6,f5,f3=[seq(j) for j in range(8)]
    H=X**8+A*X**6+B*X**5+chi*X**3
    t7=chi+A*q+B*p-2*A*B
    T=X**12+p*X**10+q*X**9+t7*X**7+f6*X**6+f5*X**5+f3*X**3
    k=p-A;l=q-B;h=chi-A*l-B*k+2*k*l
    if not h:return False
    # Check actual first four multiplications, without an inverse chart.
    a=A/2+1;g=(chi-a*B)/(A-2*a)
    gate3=(X**4+a*X**2+g*X)*(X**4+(A-a)*X**2+(B-g)*X)
    assert all(j[0] in (4,2,1,0) for j,co in S.Poly(gate3-H,X).terms() if co)
    L=X**4+k*X**2+l*X
    def pi(f):
        F=S.Poly(f,X)
        return S.Matrix([F.nth(j)-co*F.nth(8) for j,co in [(6,A),(5,B),(3,chi)]])
    mat=S.Matrix([[k-A,1,0],[l-B,0,1],[-chi,l,k]])
    W=list(mat.inv()*pi(T-H*L))
    gate4=(H+W[0]*X**4+W[1]*X**2+W[2]*X)*L
    rem=S.Poly(T-gate4,X)
    assert all(j[0] in (4,2,1,0) for j,co in S.Poly(rem.as_expr()-rem.nth(8)*H,X).terms() if co)
    def ep(m):
        return seq(m)*X**4+seq(m+1)*X**2+seq(m+2)*X
    K=T+seq(8)*H+ep(9)
    e=ep(12);u=seq(15)*T+seq(16)*H+ep(17)
    d=seq(20);D=d*H+ep(21)+seq(24)
    b=seq(25);M=K*e+u;W=M+b*K*H
    x,y,z,s=map(seq,range(26,30))
    R=seq(30)*T+seq(31)*H+ep(32)+seq(35)
    if not b*d*seq(12):return False
    for xx,yy,ss,bb in [(x,y,s,b),(0,y,1/seq(12)**2,0),(0,1/b,0,b),(1/d,0,0,b)]:
        W=M+bb*K*H
        P=yy*T+z*D
        Z,AA,BB,CC,A1,A2,G,G2=joint(T,K,H,M,D,bb,xx,yy,z,ss,R)
        # Fifth and sixth products directly from input operands.
        zero(AA-((K*e+u)*(ss*(K*e+u)+P)+R))
        zero(BB-(P*(K*(bb*H+e)+u)+R))
        zero(CC-(D*(K*(xx*T+z*(bb*H+e))+z*u)+R))
        F=S.Poly(Z,X)
        assert F.degree()<=32 and F.nth(31)==0
        assert F.nth(32)==ss*seq(12)**2+xx*d+yy*bb
        al=xx*(1+nrm2(D*K*T));be=bb*(1+nrm2(P*K*H))
        ga=ss*(1+nrm2(M*M));de=yy*(1+nrm2(T*W))
        assert all(4*nrm2(PP)<=cc*cc for PP,cc in [(A1,al),(A2,be),(G,ga),(G2,de)])
        assert 2*nrm2(Z-AA)<=al**2+be**2
        assert 2*nrm2(Z-BB)<=ga**2+al**2
        assert 2*nrm2(Z-CC)<=ga**2+de**2
        if not xx and not bb:zero(Z-AA)
        if not ss and not xx:zero(Z-BB)
        if not ss and not yy:zero(Z-CC)
    return True
done=0
for i in range(1,64):
    if row(i):done+=1
    if done==4:break
assert done==4
print("16 rational joint rows: actual gates 1 to 6, free E and 48 norm inequalities: OK")
# Rank changes in the lower linear backsolve. The full-line case can
# occur even when d,b are both nonzero: W=DK. A second example is unique.
Xpoly=lambda f:S.Matrix([S.Poly(f,X).nth(i) for i in range(33) if i not in (30,31)])
H=X**8+X**3;T=X**12+X**7;K=T+H;D=H
space=[T,H,X**4,X**2,X,S.Integer(1)]
for W,pred in [(D*K,True),(D*K+X,False)]:
    B0=S.Matrix.hstack(*(Xpoly(P) for P in [D*W]+space))
    DD=Xpoly(D*K*T-T*W)
    assert bool(B0.row_join(DD).rank()==B0.rank())==pred
print("exact full-line and singleton rank examples: OK")
