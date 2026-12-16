"""U70: two rectangles in exact polynomial arithmetic; run python3 -IB check_U70.py (SymPy)."""
from math import comb
from sympy.polys.rings import ring
from sympy import QQ
if not __debug__:
    raise RuntimeError("Enable assertions")
R,t,w=ring("t w",QQ)
C=QQ
def sq(x): return x*x
def tr(A): return list(zip(*A))
def left(A):
    B=[]
    for row in A:
        b=list(row); vals=[]
        while b:
            vals.append(b[0]<<(len(b)-1))
            b=[x+y for x,y in zip(b,b[1:])]
        B.append(vals)
    return B
def reverse(A): return [row[::-1] for row in A]
def proof(A,d):
    if all(min(row)>=0 for row in A): return 1
    if d>=25 or A[0][0]<0:
        raise ArithmeticError(('unproved',d))
    B=tr(A)
    return proof(left(B),d+1)+proof(reverse(left(reverse(B))),d+1)
checked=0
def nonneg(name,p):
    global checked
    assert p
    n,m=p.degree(t),p.degree(w)
    D,pp=p.clear_denoms()
    assert D>0 and all(x==int(x) for x in pp.values())
    Q=[[0]*(m+1) for _ in range(n+1)]
    for (i,j),z in pp.items(): Q[i][j]=int(z)
    # Ordinary coefficient row k of 50**n p(29/50+y,w).
    M=[[comb(i,k)*29**(i-k)*50**k for k in range(i+1)] for i in range(n+1)]
    B=[[sum(Q[i][j]*(50**(n-i))*M[i][k] for i in range(k,n+1)) for j in range(m+1)] for k in range(n+1)]
    def homogenize(a):
        n=len(a)-1
        return [sum(a[i]*comb(n-i,k-i) for i in range(k+1)) for k in range(n+1)]
    # Tensor Bernstein coefficients (multiply by n! m!; first transform t from [29/50,1] to [0,1])
    # B used above is the ordinary power expansion at t=29/50 + y.
    from math import factorial as f
    E=[[v*21**k*50**(n-k) for v in row] for k,row in enumerate(B)]
    E=tr([homogenize(b) for b in tr(E)])
    E=[[z*f(i)*f(n-i)*f(j)*f(m-j) for j,z in enumerate(homogenize(row))] for i,row in enumerate(E)]
    num=proof(E,0)
    if name in ("B","Q0"):
        assert num==1 and max(E[0])>0
    checked+=num
    print(name, (n,m),num,flush=True)

def mul(f,g):
    F=[R.zero]*(len(f)+len(g)-1)
    for i,v in enumerate(f):
        for j,z in enumerate(g):
            F[i+j]+=v*z
    return F
def div(f,d):
    G=list(f);q=[R.zero]*(len(f)-len(d)+1)
    for j in range(len(q)-1,-1,-1):
        q[j]=G[j+len(d)-1]
        for i,y in enumerate(d):
            G[i+j]-=q[j]*y
    assert all(x==0 for x in G)
    return q
def val(f,x):
    return sum(y*x**k for k,y in enumerate(f))

def hermite():
    alpha=C(17,25)
    a=t+(1-t)*w; b=t*alpha
    T=(1+t)*(1+t*t)
    J=T*(1-alpha**4*a**4)
    W=(1-w)*(1+a)*(1+a*a)*(1-b**4)
    assert (1-t**4)*W==T*(1-a**4)*(1-b**4)
    h=W+(J-W)*t
    m=W+(J-W)*t**2
    u=W+(J-W)*t**4
    assert u==(1+t**4-a**4-b**4)*T
    D=[a**3,a*a,a,R.one]
    E=[b**3,b*b,b,R.one]
    den=mul(D,E)
    num=[R.zero]*4+[p*(1-a**4)*(a**4-t**4)+q*(1-b**4)*(t**4-b**4) for p,q in zip(E,D)]
    d1,dt=val(den,R.one),val(den,t)
    L=d1**2*dt**2
    def tang(x,d,g):
        v=val(num,x)
        dv=sum(num[k]*k*x**(k-1) for k in range(1,len(num)))
        du=sum(den[k]*k*x**(k-1) for k in range(1,len(den)))
        return (g*g*d*v,g*g*(dv*d-v*du))
    y1,e1=tang(R.one,d1,dt)
    yt,et=tang(t,dt,d1)
    slope=(y1-yt).exquo(1-t)
    # p'=b1+2b2*x+4b4*x^3, hence b4 coefficient is 2(1-t)^2(1+t) after subtracting 2*slope.
    L0=2*(1+t)
    b4=(e1+et-2*slope).exquo((1-t)**2)
    b2=(L0*(e1-et).exquo(1-t)-4*b4*(1+t+t*t))*C(1,2)
    b1=L0*e1-2*b2-4*b4
    b0=L0*y1-b1-b2-b4
    coeff=[b0,b1,b2,R.zero,b4]
    rem=mul(den,coeff)
    DD=[x*L*L0-y for x,y in zip(num+[R.zero]*(len(rem)-len(num)),rem)]
    quotient=div(DD,mul([1,-2,1],[t*t,-2*t,1]))
    for i,y in enumerate(quotient):
        nonneg('H%d'%i,y)
    nonneg('B',b2)
    nonneg('minusD',-b4)
    N=(b1*h-3*b2*m-b4*u)*J+5*b2*h*h
    nonneg('d>=1/5',N-b2*h*h)
    nonneg('d<=4/5',4*b2*h*h-N)
hermite()

def scalar():
    h,l=w+(1-w)*t,1-w+w*t
    k=(1-t)**2*w*(1-w)
    u=w+(1-w)*t**4;v=1-w+w*t**4
    M=(1+t)*(1+t*t)
    p11=2*u+2*h*(h**3+k*(h+h+l))+(h*h+k)**2
    p12=M+h*((1+t)**2-t)+(h*h+k)*(1+t)+h**3+k*(2*h+l)
    p22=k*(2*((1+t)**2-t)+(1+t)**2)
    X=v*(p12-M)-p22*M;Y=2*k*M*M-p11*v+p22*u;Z=k*(p11*M-(p12+M)*u)
    # c=N/F, x=L/F; J_x=P/(F*R3)
    N=h*l; F=N+5*k;L=N+F; d=L*h+F*l
    R3=d*(d*d-2*L*F*t)
    P=L*h*R3-L*F*t*(d*d-L*F*t)
    V=16*t**4*F**4+v*P
    A=P*(V-8*N*t**4*F**3)
    B=F*R3*V
    def Q(a,b): return X*a*a+Y*a*b+Z*b*b
    nonneg('Q0',-Q(u,M))
    nonneg('Qp',-Q(A,B))
    nonneg('lead',X)
    # J_0<= J_{min}=(3/4)J_x
    a=3*P; b=4*F*R3
    nonneg('Jmin',M*a-u*b)
    J=v*a*a-2*k*M*a*b+k*u*b*b
    T=v*J-k*t**4*b*b
    nonneg('B2a',(T-l**4*J).exquo(k))
    nonneg('B2b',((L*T-N*l**4*J)*P*N*N-J*F**3*(L*t)**4).exquo(k))
scalar()
print('PASS:',checked,'leaves')
