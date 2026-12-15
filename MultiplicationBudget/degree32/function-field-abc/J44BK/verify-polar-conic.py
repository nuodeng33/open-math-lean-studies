"""J44BK. Exact angular identities. --cross uses python-flint for
independent first-order Jacobians and original gates on two signs of q."""
import sys
import sympy as s
if not __debug__:
    raise RuntimeError("Do not use -O")

x,y,j,I,J,p,u,v=s.symbols('x y j I J p u v')
P=I*J; z=j+3*x*y/4
S7,S9,S10,S12,R7,R9,R10,R12=s.symbols('S7 S9 S10 S12 R7 R9 R10 R12')
R11=3*(x*J+y*I)/4-p
a=x/4+(p+v)/(2*J); b=y/4+(p-v)/(2*I)
m=a-u*I; n=b-u*J
A=2*m; B=2*n; C=2*m*n
d=x-a; f=y-b; g=z-a*f-b*d
h=z-3*(x*b+y*a)+12*a*b
hE=C-A*b-B*a+2*a*b
V2=p**2+P*j/3-8*p*P*u/3+2*P**2*u**2
mu=S12-a*d
def mod(t):
    num,den=s.fraction(s.together(t))
    assert den.as_poly(v).length()==1
    return s.cancel(s.rem(num,v*v-V2,v)/s.rem(den,v*v-V2,v))
F0=A+a-d; G0=B+b-f
c=R12-I*d
R=R10-J*f-c*d
R_=R9-I*g-c*f
l=(J*R-I*R_)/(4*v)
k=(F0*R_-G0*R)/(4*v)
om=k+u*l
assert mod(g-C-A*f-B*d+2*A*B)==0
assert mod(h-(8*p*u-6*P*u*u))==0
assert mod(hE-2*P*u*u)==0
assert s.simplify(F0*J-G0*I-4*v)==0
t6=S10-b*f-mu*d-om*F0
t5=S9-a*g-mu*f-om*G0
H=mod(I*t5+J*t6+c*g+A*R_+B*R)
# B0=res(S/e^2)
B0=S7-2*a*S9-2*b*S10+3*a*a*z+6*a*b*S12-12*a*a*b*x+(3*b*b-4*a**3)*y+20*a**3*b-4*b**3
H1=mod(B0-2*mu*h+2*om*h+2*(k-om)*hE)

t=P*u-2*p/3
De=p*p/9+P*j/3
assert s.expand(V2-2*t*t-De)==0
hT=C-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
assert mod(hT-2/P*((P*u)**2-4*p*P*u/3-4*P*j/3))==0
assert mod(R-k*I-l*F0)==0 and mod(R_-k*J-l*G0)==0
assert s.expand(R11-I*f-J*d)==0
G=H.xreplace({v:-v})
pres=s.cancel((H+G)/2)
k0=s.factor((H-G)*v/2)
C0=s.factor(k0/(t*t-p*t-De))
B1=s.factor(pres.diff(u)/P)
g0=s.cancel(pres-B1*t)
assert not ((C0.free_symbols|B1.free_symbols|g0.free_symbols)&{u,v})
assert s.simplify(C0.diff(R10)-1/I)==0
assert s.simplify(B1.diff(R12)+p/P)==0 and B1.diff(R10)==0
assert mod(H-g0-B1*t-C0*(t*t-p*t-De)/v)==0
def tilt(F):
    return J*F.diff(S9)-I*F.diff(S10)+(x*J-y*I)*F.diff(S7)/2
assert mod(tilt(H))==0 and mod(tilt(H1)+2*v)==0
assert H1.diff(S7)==1 and H.diff(S7)==0
print("prefix, two guards, conic, H=g+B*t+C*(t^2-p*t-Delta)/v, tilt: exact")
# Q of J44BI
w=s.Symbol("w")
aw=(x-w*I)/2; bw=(y-w*J)/2; cw=(z-w*R11)/2-aw*bw
dw=(S12-w*R12-aw**2)/2
ew=(S10-w*R10-bw**2-2*aw*dw)/2
fw=(S9-w*R9-2*aw*cw-2*bw*dw)/2
Q=s.expand((S7-w*R7)/2-aw*fw-bw*ew-dw*cw)
assert s.expand(tilt(Q))==0
L=s.Symbol("L")
sample={x:1,y:1,j:1,p:0,I:1,J:1,S12:0,R12:0,R10:0,R9:0,
        R7:-s.Rational(37,32),S10:-L,S9:L,S7:-40}
assert s.cancel(H.subs(sample)+s.Rational(37,32)-s.Rational(5,8)*(u*u-s.Rational(1,3))/v)==0
assert s.expand(64*Q.subs(sample)+10*w**4-18*w**3-9*w*w-5*w+1265)==0
assert s.count_roots(Q.subs(sample),0,s.oo)==0
for su in [1,-1]:
    for sv in [1,-1]:
        tag={**sample,u:su*s.sqrt(3)/3,v:sv}
        value=H1.subs(tag)
        assert s.simplify(value.subs(L,40)*sv)<0
        assert s.simplify(value.subs(L,0))<0
        assert s.simplify(hT.subs(tag)+2)==0 and s.simplify(hE.subs(tag)-s.Rational(2,3))==0
print("BI no positive root; four real simple flags: L=40 both tau signs, L=0 only tau>0")

def cross():
    from flint import fmpq as F, fmpq_poly, fmpq_mat
    X=fmpq_poly([0,1]); one=X**0; O=one-one
    ds=[3]+list(range(5,31))
    def V8(P):
        return P.degree()<=8 and not P[7]
    def E(P):
        return P.degree()<=4 and not P[3]
    dets=[]
    # Neither the conic solver nor a preassigned target is used.
    # Generate the actual 27 columns as first differentials of the original AA graph.
    for i in range(1,5):
        for q0 in (F(0),F(1,128),F(-1,128)):
            X0=F(i+1);Y0=F(2-i); W0=F(3+i); pi=q0*q0
            aa=F(i+2,3); bb=F(-2*i,5);mm=F(i+3,5);nn=F(1-i,7)
            kk=F(-3,5); oo=F(i+1,6); amp=F(-1,i+3); rr=F(i+5,3); cc=F(i-3)
            dd=X0-aa; ff=Y0-bb
            low=2*X**6-(2*i+1)*X**5+3*X**3
            P0=X**4+mm*X**2+nn*X
            D=X**8+2*mm*X**6+2*nn*X**5+2*mm*nn*X**3+low*pi
            assert E(D-P0**2-low*pi)
            A0,B0,C0=D[6],D[5],D[3]
            gg=C0+A0*ff+B0*dd-2*A0*B0
            ZZ=gg+aa*ff+bb*dd
            S= X**16+X0*X**14+Y0*X**13+W0*X**12+ZZ*X**11
            S+=sum((F(i+u,5+u)*X**u for u in range(11)),O)
            ee=X**4+aa*X**2+bb*X; gam=W0-aa*dd-oo
            T=X**12+dd*X**10+ff*X**9+gg*X**7
            for j0 in (6,5,3):
                T+=X**j0*(S-(T+D*oo)*ee-T*gam)[j0+4]
            U=T+kk*D
            M=S+amp*one+(U**2//S)*(pi/2)-one*(pi**2/8)
            Z0=M-(T+D*oo)*ee-T*gam
            assert V8(Z0)
            Y=M**2-U**2*pi-U*P0*(2*amp)+T*rr+D*cc+low*(amp**2)
            R0=Y-S**2
            assert R0.degree()<=15 and R0[15]==-pi*(U**2%S)[15]
            ht=C0-A0*(ff-B0)-B0*(dd-A0)+2*(dd-A0)*(ff-B0)
            he=C0-A0*bb-B0*aa+2*aa*bb
            assert ht and he
            if not q0:
                def ss(a):return s.Rational(str(a))
                I0=R0[14]; J0=R0[13]
                p0=3*(X0*J0+Y0*I0)/4-R0[11]
                vals={x:X0,y:Y0,j:ZZ-3*X0*Y0/4,p:p0,I:I0,J:J0,S7:S[7],S9:S[9],
                      S10:S[10],S12:S[12],R7:R0[7],R9:R0[9],R10:R0[10],R12:R0[12],
                      u:1/(2*amp),v:(J0*(4*aa-X0)-I0*(4*bb-Y0))/4}
                vals={k:ss(z) for k,z in vals.items()}
                assert vals[v] and vals[I] and vals[J]
                for val,exact in [(H,R0[7]),(H1,(U**2%S)[15]),(k,kk),(om,oo)]:
                    assert val.subs(vals)==ss(exact)
                continue
            N=U*q0+P0*(amp/q0); read=cc+amp**2/pi
            assert E(Y-(M**2-N**2+T*rr+D*read))
            cols=[]
            for c in range(27):
                def basis(j):return int(c==j)
                dD=X**6*basis(0)+X**5*basis(1)+X**3*basis(2)
                dg=(dD[3]+(ff-2*B0)*dD[6]+(dd-2*A0)*dD[5]+B0*basis(3)+A0*basis(4))
                dT=(X**10*basis(3)+X**9*basis(4)+X**7*dg
                    +X**6*basis(5)+X**5*basis(6)+X**3*basis(7))
                dE=X**2*basis(8)+X*basis(9)
                dZ=sum((X**a0*basis(12+j0) for j0,a0 in enumerate([8,6,5,4,3,2,1,0])),O)
                dM=(dT+oo*dD+D*basis(10))*ee+(T+oo*D)*dE+gam*dT+T*basis(11)+dZ
                dN=(q0*dT+q0*kk*dD+T*basis(20)+D*basis(21)
                    +X**4*basis(22)+X**2*basis(23)+X*basis(24))
                cols.append(2*M*dM-2*N*dN+dT*rr+T*basis(25)+dD*read+D*basis(26))
            det=fmpq_mat([[w[j0] for w in cols] for j0 in ds]).det()
            assert det
            dets.append(1 if det>0 else -1)
    print("direct monic A: 4 rational boundary lifts, 8 punctured Jacobians",dets)
if "--cross" in sys.argv:cross()
print("J44BK OK")
