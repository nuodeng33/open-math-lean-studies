"""J44AX: common surface, Laurent identities, signs and guard transfer.
Python 3 with SymPy 1.14.0. --cross additionally uses python-flint 0.9.0.
This is an algebra check, not a proof that the total degree is positive.
"""
import sys
import sympy as S
if not __debug__:
    raise RuntimeError("assertions required")
def zero(f):
    assert S.expand(f)==0
X,T,K,H,D,F,R,r,s,t,b,g=S.symbols("X T K H D F R r s t b g")
a=1-t*g**2
v=r*(s-b*r)
N=F**2-g**2*D*K*T
Z=D*K*T+b*K*D**2+(r*T+s*D)*F+t*N+R
ZA=(F/g)*(F/g+g*(r*T+s*D))+R
ZB=(T+b*D)*(K*D+r*F)+R
ZC=D*(K*(T+b*D)+s*F)+R
zero(Z-ZA-a*(D*K*T-(F/g)**2)-b*K*D**2)
zero(Z-ZB-(s-b*r)*D*F-t*N)
zero(Z-ZC-r*T*F-t*N)
zero((-s*S.diff(v,r)+r*S.diff(v,s))-(r*r-s*s+2*b*r*s))
zero((r*r-s*s+2*b*r*s).subs(s,b*r)-r*r*(1+b*b))
zero(a+t*g*g-1)
print("A/B/C deletion, angle derivative and leading normalization: OK")

# Head computation in reversed polynomials, j=X^(-1).
j,A,B,c,p,q,k,l,f,d,m,n,i=S.symbols("j A B c p q k l f d m n i")
t7=c+A*q+B*p-2*A*B
k=p-A;l=q-B;h=c-A*l-B*k+2*k*l
Tr=1+p*j**2+q*j**3+t7*j**5
Hr=1+A*j**2+B*j**3+c*j**5
Kr=Tr+i*j**4
Dr=Hr+d*j**4
Fr=Kr*(g+m*j**2+n*j**3)+f*j**4
# Each truncated head is exact through j^5. rTF, sDF, bKD^2 retain
# neither j^2, j^3 nor j^5; bKD^2 and rTF may affect j^4.
Y=S.Poly(a*Dr*Kr*Tr+t*Fr**2+j**4*(b+r*g),j)
y2=Y.nth(2);y3=Y.nth(3);y5=Y.nth(5)
aa=y2-2*p;bb=y3-2*q;cc=y5-2*t7-2*p*q-2*q*aa-2*p*bb
zero(Y.nth(0)-1);zero(Y.nth(1))
zero(aa-a*A-2*t*g*m);zero(bb-a*B-2*t*g*n);zero(cc-a*c-2*t*m*n)
hstar=cc-l*aa-k*bb+2*k*l
zero(hstar-a*h-2*t*(m-k*g)*(n-l*g))
d1=aa-A;d2=bb-B;d3=cc-c;u=t*g*g
zero((A*B/2-c)*u*u-(d3-(A*d2+B*d1)/2)*u+d1*d2/2)
# Degree 4 head: res is the coefficient at deficit 5.
def res4(numerator,denominator):
    num=S.Poly(numerator,j);den=S.Poly(denominator,j)
    v=[]
    for k in range(6):
        v.append(S.expand(num.nth(k)-sum(den.nth(l)*v[k-l] for l in range(1,k+1))))
    return v[-1]
zero(res4(Dr**2,Tr)-h)
zero(res4(Y.as_expr()*Hr,Tr**3)-hstar)
# For Y/(KT) and Y/T^2 the required deficit is 9, not 5.
f6,f5,f3,k4,d2,d1,d0,fu=S.symbols("f6 f5 f3 k4 d2 d1 d0 fu")
T9=Tr+f6*j**6+f5*j**7+f3*j**9
K9=T9+i*Hr*j**4+k4*j**8
D9=Dr+d2*j**6+d1*j**7+d0*j**8
F9=K9*(g+m*j**2+n*j**3)+f*j**4*T9+fu*j**8
def mult(*multiple):
    cur=[S.Integer(1)]+[S.Integer(0)]*9
    for fact in multiple:
        f=S.Poly(fact,j)
        cur=[S.expand(sum(cur[l]*f.nth(k-l) for l in range(k+1))) for k in range(10)]
    return cur
Y9=[sum(row) for row in zip(mult(a,D9,K9,T9),mult(t,F9,F9),mult(b*j**4,K9,D9,D9),
                              mult(r*j**4,T9,F9),mult(s*j**8,D9,F9))]
def res8(den):
    out=[]
    for k0 in range(10):
        out.append(S.expand(Y9[k0]-sum(den[l]*out[k0-l] for l in range(1,k0+1))))
    return out[-1]
zero(res8(mult(K9,T9))-b*h-2*i*t*(m-k*g)*(n-l*g))
zero(res8(mult(T9,T9))-(b-a*i)*h-2*i*hstar)
print("shared 30/29/27 head cone, residue and rank-one quadratic: OK")
x,M=S.symbols("x M")
zero((2+x**2)**2-4*(M-x)-(x**4+4*(x+S.Rational(1,2))**2+3-4*M))
zero(4*x*(1-x)-(1-(1-2*x)**2))
print("two-sheet shear discriminant and q equation: OK")
if "--cross" not in sys.argv:
    sys.exit(0)

from flint import fmpq as Q, fmpq_mat as Mat, fmpq_poly as Poly
X=Poly([0,1])
def ep(c):
    return c[0]*X**4+c[1]*X**2+c[2]*X
def e0(c):
    return ep(c[:3])+c[3]
def flag(z):
    A,B,c,p,q,f6,f5,f3,i=z[:9]
    H=X**8+A*X**6+B*X**5+c*X**3
    T=X**12+p*X**10+q*X**9+(c+A*q+B*p-2*A*B)*X**7+f6*X**6+f5*X**5+f3*X**3
    K=T+i*H+ep(z[9:12])
    h=c-A*(q-B)-B*(p-A)+2*(p-A)*(q-B)
    return H,T,K,h
def vp(c,H,T):
    return c[0]*T+c[1]*H+ep(c[2:5])
def vec(P):
    return [P[i] for i in range(31)]
def full(c):
    # Tangent chart c[1] = dtheta at 0; r0,s0 on unit circle.
    t,dt,b=c[:3];r=r0-s0*dt;s=s0+r0*dt
    H,T,K,h=flag(c[3:15])
    D=H+e0(c[15:19]);F=K*ep(c[19:22])+vp(c[22:27],H,T)
    R=vp(c[27:32],H,T)+c[32]
    a=1-t*c[19]**2;v=r*(s-b*r)
    Z=a*D*K*T+b*K*D**2+(r*T+s*D)*F+t*F**2+R
    assert Z[31]==0 and Z[32]==1 and Z.degree()==32
    return vec(Z)+[a*t-b*v,a*v+b*t]
def raw(c,key):
    # Ordinary ordered sources in the orientations fixed in the text.
    if key=='A':
        H,T,K,h=flag(c[:12])
        P=c[12]*T+c[13]*H+e0(c[14:18])
        G=K*(X**4+c[18]*X**2+c[19]*X)+vp(c[20:25],H,T)
        Z=G*(G+P)
    else:
        H,T,K,h=flag(c[1:13]);D=H+e0(c[13:17])
        if key=='B':
            P=T+c[0]*H+e0(c[13:17])
            Z=P*(K*(H+ep(c[17:20]))+vp(c[20:25],H,T))
        else:
            P=T+c[0]*H+ep(c[17:20])
            Z=D*(K*P+vp(c[20:25],H,T))
    return vec(Z+vp(c[25:30],H,T)+c[30])
def jac(fn,c):
    # A single coordinate has polynomial degree <= 6, even on the angle tangent.
    rows=[]
    for k in range(len(c)):
        v=[Q(0)]*len(c)
        for j,w in ((1,45),(2,-9),(3,1)):
            x=c.copy();y=c.copy();x[k]+=j;y[k]-=j
            fx=fn(x);fy=fn(y)
            v=[a+w*(b-d) for a,b,d in zip(v,fx,fy)]
        rows.append([a/60 for a in v])
    return Mat(rows).transpose()
def physical(c,key):
    t,_,b=c[:3];z=c[3:15];D=c[15:19];g=c[19];F=c[19:27];R=c[27:]
    if key=='A':
        x=g*r0;y=g*s0
        a=z+[x,y]+[y*k for k in D]+[m/g for m in F[1:]]+R
        ratio=-s0**4*(t*t+(r0*(s0-b*r0))**2)
    else:
        h=r0 if key=='B' else s0
        m=1 if key=='B' else b
        # K in the V+ basis has coordinates (1,j,K4,K2,K1).
        k0=[1]+z[8:12]
        w=[m*d for d in D[:3]]+[m*D[-1]*a for a in k0]
        K=[h*f+a for f,a in zip(F,w)]
        a=[b]+z+([b*d for d in D] if key=='B' else D)+K+R
        ratio=(b**4*r0**8 if key=='B' else -s0**8)*(1+b*b)
    assert len(a)==31
    assert full(c)==raw(a,key)+[0,0]
    J=jac(lambda w:raw(w,key),a)
    J0=jac(full,c)
    assert J.det()!=0 and J0.det()==ratio*J.det()
    return int(J.det()>0)*2-1
def linear(c):
    H,T,K,h=flag(c[3:15]);D=H+e0(c[15:19])
    F=K*ep(c[19:22])+vp(c[22:27],H,T)
    V=[T,H,X**4,X**2,X,Poly([1])]
    def rank(polys):
        return Mat([vec(g) for g in polys]).rank()
    assert rank([K*D**2,F**2-c[19]**2*D*K*T]+V)==8
    L=[K*X**4,K*X**2,K*X]+V[:-1]
    for Z in [T,D,T+D]:
        assert rank([K*D**2]+[Z*f for f in L]+V)==15
    assert h
for nrow in (1,2):
    c=[Q((13*j*j+5*j*nrow+7*nrow+1)%47-23,7) for j in range(33)]
    c[1]=Q(0)
    linear(c)
    signs=[]
    for key in "ABC":
        r0=Q(3,5);s0=Q(4,5)
        if nrow==2:r0=-r0
        c[0]=Q(0);c[2]=Q(4,3)
        if key=='A':
            c[0]=1/c[19]**2;c[2]=Q(0)
        elif key=='B':
            c[2]=s0/r0
        else:
            r0=Q(0);s0=Q(1)
            if nrow==2:c[2]=Q(0)
        signs.append(physical(c,key))
    print("actual 33x33 / 31x31 determinant ratios A,B,C; row",nrow,"ordinary signs",*signs)
print("linear columns 8 and 15, all slots, both r signs and b=0 at C: OK")

# Transfer one extra guard on the four existing J15 boxes.
# Source data: ../J15/axis-seeds.txt, git blob 828cad992555317f376c28a98a2dc74d1c02853a.
# This checks the guard on the certified box, not the J15 contraction proof again.
seeds="""B -30 -32833262450 38756759695 -9916315623 -12434391722 4549142214 -16670505298 22284940161 -33583368775 -19378379848 -11707571089 -5896216484 8683459280 -13172025753 1251293936 -10597948299 13841673344 -2975861311 34360540410 2380253039 1566487137 12212722667 290587643 8663407822 6303581063 846068432 -1960635151 3051817045
B 30 16576228618 102870390198 20252773091 -8805117451 37339202706 12242149120 -10732485927 41711885691 -51435195099 -25740051118 26127631329 20785106393 -3735856701 -13245963772 -6469991877 2779715909 4927855179 -3153633093 -11108543385 -2306129297 10997327562 -3240654615 3560400676 -1815119035 -1307107893 823117196 -397037491
C -30 -47337412785 -20196831958 -17496200461 13803228305 -12125462827 32957472163 3509376806 -26331293608 10098415979 -7183138031 -665260244 -15882879855 3357083371 -2259822906 -16325465842 -10007562302 -1607836446 -46861177283 -9090239984 -5709846084 14675010509 -3892505530 -564941616 -1252738607 3433710309 258039155 2400789105
C 30 -5112531977 -23111787960 23048850666 14509887855 6672758423 -14918973468 3468393792 52556265989 11555893980 -22648274902 -1995645041 -1664357053 -5566539324 4767233250 4110955029 -2234542873 524762396 -5854261372 2858844535 4836041458 -9661060480 -1520781686 -312145786 948196057 -1001977151 326079378 601397986
"""
def j15(c):
    A,B,d4,chi,d2,d1,d0,p,q=c[:9]
    D=X**8+A*X**6+B*X**5+chi*X**3+d4*X**4+d2*X**2+d1*X+d0
    M=X**12+p*X**10+q*X**9+(chi+A*q+B*p-2*A*B)*X**7
    M+=sum(t*X**i for t,i in zip(c[9:17],(8,6,5,4,3,2,1,0)))
    U=c[17]*D+ep(c[18:21]);V=e0(c[22:26])
    if key=='B':
        U+=c[21]
        Y=D*(M**2-U**2)+V*(M+U)+c[26]*D
    else:
        Y=D*(M**2-U**2+c[21]*D+V)+c[26]*M
    return [Y[i] for i in tags]
def grid(x,k):
    return Q((x*k).p//(x*k).q,k)
tags=[i for i in range(31) if i not in (0,1,2,4)]
for line in seeds.splitlines():
    key,axis,*entries=line.split()
    c=[Q(int(a),10**11) for a in entries]
    sign=int(axis)//30
    dc=jac(j15,c).solve(Mat([[a-sign*(i==30)] for i,a in zip(tags,j15(c))]))
    v=[grid(u-dc[i,0],10**27) for i,u in enumerate(c)]
    Dinv=jac(j15,v).inv()
    def wt(k):
        x=max(sum(abs(Dinv[k,i]) for i in range(27)),Q(1,1000))
        return grid(x,10**6)+Q(1,10**6)
    radius=Q(8 if key=='B' else 4,10**7)*(wt(9)+wt(17))
    assert abs(v[9]+v[17])-radius>Q(1,5)
    print("J15",key,axis,"|P_H| > 1/5 in box; variation <",
          int(radius*10**6)+1,"/10^6")
