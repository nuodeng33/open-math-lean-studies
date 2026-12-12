"""Bilinear obstruction to normal poles at a finite quadratic/cubic pair."""
from sympy import symbols,expand,Matrix,eye,factor
q,r,k,a,b,c=symbols('q r k a b c')
C=q+k;L=q+r;T=q+a-r-k; S=q**2+(a-r)*q+b-r*(a-r)
beta=c-r*(b-r*(a-r));Z=3*r**2-2*a*r+b
B=q*L*T+beta;G=S+C*L
def lc(F):
 return [expand(F).coeff(q,j) for j in (3,2,1,0)]
def lift(x,m,f,u,v):
 return x*B+(m*q+f)*G+L*C*u+L*v
M=Z;X=-2*M;F=r*M+2*beta
U=-lc(lift(X,M,F,0,0))[1]
V=-lc(lift(X,M,F,U,0))[2]
K=(X,M,F,U,V)
assert expand(lift(*K))==0
def mixed(left,right):
    x,m,f,u,v=left; y,n,g,s,t=right
    sigma=x*n+y*m-2*x*y
    Q1=x*q*T+C*(m*q+f+u)+v
    Q2=y*q*T+C*(n*q+g+s)+t
    mix=q*G*sigma+q*L*(x*(n*q+g+s)+y*(m*q+f+u))+(m*q+f)*Q2+(n*q+g)*Q1
    return lc(mix-lc(mix)[0]*(B+q*G)/3)[1:]
def matrix():
 return Matrix.hstack(*(Matrix(mixed(K,e)) for e in eye(5).tolist()))

def cross(j,n,direction):
    x,m,f,u,v=direction
    W=expand(L*(j*(m*q+f+u)+x*n*q)+n*(x*q*T+C*(m*q+f+u)+v)+(m*q+f)*(j*T+C*n))
    W=expand(W-W.coeff(q,2)*G/2)
    return W.coeff(q,1),W.coeff(q,0)


def check():
    AA=matrix()
    x,m,f,u,v,j,n=symbols('x m f u v j n')
    assert (AA*Matrix(K)-Matrix(mixed(K,K))).applyfunc(expand)==Matrix.zeros(3,1)
    assert expand(mixed(K,K)[0]-2*a*Z**2)==0
    assert AA.subs({k:2,a:5,b:7,c:11,r:3})[:,[2,3,4]].det()==-3328
    assert AA[0,4]==0 and expand(AA[0,2]+2*Z)==0 and expand(AA[1,4]-Z)==0
    assert all(not expand(x).has(k) for x in mixed(K,K))
    # Sections of the surjection onto odd directions, multiplied by S.
    for order in range(4):
        Y=q**order
        x0=lc(Y)[0]*Z
        f0=expand(Y.subs(q,-r)-beta*lc(Y)[0])
        u0=lc(Z*Y-lift(x0,0,f0,0,0))[1]
        v0=lc(Z*Y-lift(x0,0,f0,u0,0))[2]
        vector=(x0,0,f0,u0,v0)
        assert expand(lift(*vector)-Z*Y)==0
        assert all(not expand(z).has(k) for z in AA*Matrix(vector))

    # Exceptional S=0. The two constraints can be solved before taking the image.
    cut={b:2*a*r-3*r**2}
    b0=expand(beta.subs(cut));R0=k+2*r-a
    assert expand(mixed(K,K)[1].subs(cut)+8*b0**2)==0
    test=Matrix([0,2*b0*(-R0*x+R0*m+u),2*b0*(R0*f+k*u+v)])
    assert ((AA*Matrix([x,m,f,u,v])).subs(cut)-test).applyfunc(expand)==Matrix.zeros(3,1)
    u0=R0*(x-m);v0=-R0*f-k*u0
    assert not expand(lift(x,m,f,u0,v0).subs(cut)).has(k)
    z1,z0=cross(j,n,K)
    assert expand(z1-Z*(a*j-5*j*k+2*k*n))==0
    assert expand(z0.diff(c)-2*(a-k-2*r)*(j-n))==0
    assert expand(z0.subs(cut)+2*(j-n)*R0*b0)==0
    assert cross(-2,1,[0,0,0,0,1])==(0,1)
    assert cross(-2,1,[0,0,1,0,0])[0]==-2
    assert expand((-4*q*L+2*q*(-2*T+C)).subs(k,a/3)+2*q*(a+3*q))==0
    print("Finite core: both singular strata, sections independent of k, and all three mixed obstructions.")


if __name__=='__main__':
    check()
