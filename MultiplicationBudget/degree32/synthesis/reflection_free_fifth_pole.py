"""Fifth slot, G=1. Symbolic estimates in the full independent-shift model."""
from reflection_free_rows import section,div,add,sub,mul,scale,fmpq_mpoly_ctx
from sympy import symbols,expand,groebner
ring=fmpq_mpoly_ctx.get(('K','l','d8','F','p','X','d','w','q','H','y29')+
                        tuple('y'+str(i) for i in range(2,33,2))+
                        tuple('v'+str(i) for i in range(7,33,2)))
K,lm,d8,F,p,X,d,w,q,H,y29,*labels=ring.gens()
Z,O=ring.constant(0),ring.constant(1)
Y=[Z]*32+[O]
Y[29]=y29
Y[27]=3*H-15*K*lm/8+7*y29*labels[0]/8
for i,v0 in enumerate(labels[:16]):
    Y[30-2*i]=v0
for i,v0 in enumerate(labels[16:]):
    Y[25-2*i]=v0
a,b=(3*Y[30]-K)/8,(3*y29-lm)/8
T,V,W,L,P,h=section(Y,a,b,d8,F,O,Z)
assert h==H
T[3]-=p/2
W,L=div(T,V)
P,R=div(sub(Y,mul(V,mul(T,T))),T)
A,B,k,l=V[6],V[5],W[2],W[1]
assert P[11]==p and P[10]==0 and P[9]==A*p
j=L[3]-k-l*F
psi=j+p/2
N=V[4]*p-P[7]
Ystar=(128*Y[26]-112*Y[28]*Y[30]+35*Y[30]**3)/384

def pi(poly,i):
    return poly[i]-poly[8]*(V+[Z]*4)[i]

def cols(poly):
    a6,a5,a3=(pi(poly,i) for i in (6,5,3))
    return a6-F*a5,a5,a3-k*a5-l*a6

U=[Z,B-l,A-k,Z,O]
G4=sub(sub(V,mul(U,W)),[Z,Z,Z,h])
W2=[Z,O,F]
A6,A5,A3=cols(add(mul([Z,Z,Z,h],V),scale(mul(U,L),-1),mul(V,W2)))
B6,B5,B3=cols(sub(mul(U,G4),mul(U,W2)))
U6,U5,U3=cols(P)
M0=j-p

def residuals():
    # D=T+(W+X*Xphy^2+d*Xphy)/w+q/w^2. Clear w^5 before division.
    E=add(scale(W,w),[q,w*d,w*X])
    D=add(scale(T,w**2),E)
    # qcorr is the usual quotient correction multiplied by w^3
    Q=div(mul(W,P),T)[0]
    corr=add(scale(W,w),[2*q+w*X**2-w**2*d*p,2*w*d-w**2*X*p,2*w*X],scale(Q,-w**2))
    rem=sub(scale(add(scale(R,w**4),scale(mul(E,P),-w**2),mul(mul(E,E),V)),w),mul(corr,D))
    assert not any(rem[12:])
    out=[]
    for i in (11,10,9,7,6,5,3):
        divisor=w**(3 if i==11 else 2)
        val=pi(rem,i)
        assert not val%divisor
        out.append(val//divisor)
    r11,r10,r9,r7,r6,r5,r3=out
    r9-=A*w*r11
    r7-=A*r9+B*r10+V[4]*w*r11
    assert not r7%w
    r7=r7//w
    r3-=k*r5+l*r6
    def adj(pp):
        return pp-(pp.derivative(8).derivative(5)*r10+
                     pp.derivative(8).derivative(6)*r9)/2
    return r11,r10,r9,r7,adj(r6),adj(r5),adj(r3)

r11,r10,r9,r7,r6,r5,r3=residuals()
def order(m,m0,b0,mode=0):
    # Test (m0,b0)=(6,0),(6,12), endpoints of 0 <= ord(B) <= 2 ord(m).
    if mode==0: w0=[m0,m0,0,b0,b0,m0+b0,m0,2*m0,m0,b0,b0//2]
    if mode==1: w0=[m0+b0,m0,0,b0,b0,m0+b0,m0,2*m0,m0,b0,b0//2]
    if mode==2: w0=[m0+b0,m0,0,b0,b0,m0+b0,m0,2*m0,m0,2*m0+b0,b0//2]
    if mode==3: w0=[m0+b0,m0,0,b0,m0+b0,m0+b0,m0,2*m0,m0,2*m0+b0,m0]
    w0 += [b0*i//6 for i in range(2,33,2)]+[w0[9]+(i-5)*b0//6 for i in range(7,33,2)]
    return sum(int(i)*wt for i,wt in zip(m,w0))
def check(pol,n,b1,mode=3):
    bad=[]
    for m1 in pol.to_dict():
        r=order(m1,6,0,mode)-6*n
        a0=order(m1,6,12,mode)-6*n-12*b1
        if min(r,a0)<0 or (mode==3 and a0==0 and not m1[10]):bad.append((r,a0,m1))
    assert not bad,bad[:2]
def boot():
    check(r6-K,1,1,0)
    check(N,0,1,0)
    check(r7+j-p,1,1,1)
    check(r3-H+q*(2*j-p),2,1,1)
def fine():
    check(N+2*F/3,0,1)
    check(psi-5*lm**3/128-3*lm*Ystar/8,1,1)
    check(r7-(K+lm*F+p-j-2*X-2*d*F+q*N+w*(lm-d)/3),1,1)
    check(r6-K-lm*w+2*F*q+3*X+2*d*w+w*q/3,1,1)
    check(r3-H+4*X*d+q*(2*j-p)-w*(5*lm**2/16-4*F/3+Ystar-2*w/9),2,1)
    check(r11+q*p-2*X*d-w*N+w**2/27,2,1)
    check(r5-lm+3*d+2*q,1,0)
    check(U6-O/3,0,0)
    check(U3,0,1,2)
    check(A6,0,1,2)
    check(A3-5*lm**2/16+4*F/3-Ystar,0,1)
    check(B6-5*lm**2/16-Ystar,0,1)
    check(B3+5*K/3-5*lm**3/16+5*lm*F/3-lm*Ystar,1,1)
    check(B5+5*O/3,0,0)
    check(r10-2*X*q-w*(-F+d**2-w/3),2,1)
    check(r9-2*d*q+w,2,0)


def cone():
    # Formal initial forms. q,d are scaled by the same element, and one
    # of them is a unit. e=1/alpha can also have zero residue.
    d,q,e,R,F=symbols('d q e R F')
    w=2*q*d;lm=3*d+2*q
    j=-2*e*F/3
    p=5*lm**3/64+3*lm*R/4-2*j
    N=-2*F/3
    M=j-p
    Xr=F-d**2+w/3
    X=d*Xr
    K=3*X+2*q*F+w*(2*d-lm+q/3)
    R11=q*p-2*X*d-w*N+w**2/27
    R7=M-K-lm*F+2*X+2*d*F-q*N-w*(lm-d)/3
    R3=e*p-4*X*d-q*(2*j-p)+w*(5*lm**2/16-4*F/3+R-2*w/9)
    S6=2*q*(K-lm*F-e*(5*lm**2/16+R)+e**3/3)+e**2*(F-Xr)
    S3=2*q*(2*K*lm+3*e*p/2-M*lm+e*(5*K/3-145*lm**3/384-13*lm*R/8+5*lm*F/3)+e**2*(-5*lm**2/16+4*F/3-R))+e**2*(-K+M-lm*Xr)
    E=[expand(r) for r in (R11,R7,R3,S6,S3)]

    alt=2*q*(2*K*lm-e*p-M*lm-e*(-5*K/3+5*lm**3/16-5*lm*F/3+lm*R+5*M/3)
             -e**2*(5*lm**2/16-4*F/3+R))+e**2*(-K+M-lm*Xr)
    assert expand(alt-S3)==0
    linear=[pp.coeff(F)*F+pp.coeff(R)*R for pp in E]
    for direction in ({q:1},{q:0,d:1}):
        for eqs,sub in [(E,{R:0}),(linear,{R:1}),(linear,{F:1})]:
            result=groebner([pp.subs(direction|sub) for pp in eqs],F,R,e,d,domain='QQ')
            assert list(result)==[1]
    print('All six initial ideals are the unit ideal over Q.')


if __name__=='__main__':
    boot()
    fine()
    print('All eleven coefficient estimates verified at both endpoints.')
    cone()
