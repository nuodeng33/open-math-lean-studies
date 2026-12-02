"""Check the rank-seven image-of-z² chart over Q, including all 3x3 minors.

The largest necessary factor has degree 258 in the reduced quartic-base
coordinate. Keeping only two minors introduces an extraneous degree-87
factor; this program uses every minor before factoring the eliminant.
"""
from itertools import combinations
from flint import fmpq_poly
from quartic_scale_jet import base_model, coeff, determinant
from d1_nzero_jets import Rational as F


def equations():
    ctx,mat,base=base_model();F.ring=ctx
    z,c,p,r,d=ctx.gens()
    first=[v for i,v in enumerate(mat) if i!=2]
    m0=determinant([v[1:] for v in first]);m1=-determinant([v[:1]+v[2:] for v in first])
    mu=(15*m0-6*m1)/4
    change=list(ctx.gens());change[3]=p*p*r;change[4]=p**3*d
    mu=mu.compose(*change)
    assert mu.degrees()[4]==1
    dval=F(-mu.subs({4:0}),mu.derivative(4))
    det=determinant(mat)
    def inner(f):
        ff=f.compose(*change)
        return sum((F(coeff(ctx,ff,4,i))*dval**i for i in range(int(ff.degrees()[4])+1)),F(0))
    tc=inner(det.derivative(1));assert tc
    tval=-inner(det.subs({1:0}))/tc
    def sub(f):
        return sum((inner(coeff(ctx,f,1,j))*tval**j for j in range(int(f.degrees()[1])+1)),F(0))
    use=[v for i,v in enumerate(mat) if i!=3]+[
        [ctx.constant(15)/4,-ctx.constant(3)/2]+[ctx.constant(0)]*6]
    den=sub(determinant(use));assert den
    def cramer(i,j):
        a=[[v for col,v in enumerate(row) if col!=j] for ind,row in enumerate(use) if ind!=i]
        return sub((-1)**(i+j)*determinant(a))/den
    K=[cramer(7,j) for j in range(8)];J=[cramer(2,j) for j in range(8)]
    # Check that the omitted row is also satisfied in the actual square map.
    for vec,slot in ((K,None),(J,2)):
        for i,row in enumerate(mat):
            ans=sum((sub(z)*v for z,v in zip(row,vec)),F(0))
            assert not ans-int(slot==i)
    C,D,alpha,U,Bc,Bd=map(sub,base)
    def bilinear(a,b):
        c1=a[0]*z+a[1];d1=a[2]*z*z+a[3]*z+a[4]
        c2=b[0]*z+b[1];d2=b[2]*z*z+b[3]*z+b[4]
        return (2*C*d1*d2+2*D*(c1*d2+c2*d1)+alpha*(2*D*c1*c2+2*C*(c1*d2+c2*d1))+
                D*(c1*b[5]+c2*a[5])+d1*(c2*U+C*b[5]+b[6])+d2*(c1*U+C*a[5]+a[6]))
    def slot(f,j):return F(coeff(ctx,f.p,0,j),f.q)
    high=(5*Bc-z*Bd)/2
    forms=((Bc+z*Bd)/3-z**6,high*K[0]**2+bilinear(K,K),high*K[0]*J[0]+bilinear(K,J))
    forms=[f-slot(f,5)*Bd/2 for f in forms]
    # z¹ can receive the translated Gamma*z² target and is not a zero equation.
    rows=[tuple(slot(f,j) for f in forms) for j in (0,2,3)]
    delta=F(p+ctx.constant(1)/2)**2-ctx.constant(3)/4
    rows.append((delta,30*K[0]**2*delta+2,30*K[0]*J[0]*delta))
    def minor(a,b,c):
        return (a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+
                a[2]*(b[0]*c[1]-b[1]*c[0]))
    return ctx,[minor(*row).p for row in combinations(rows,3)],[p,2*p+1,dval.q,tval.q,den.p]


def field_check(rows,guards,mod):
    def as_poly(f):
        a=[fmpq_poly([])]*(int(f.degrees()[2])+1);x=fmpq_poly([0,1])
        for exponent,c in f.to_dict().items():
            j=int(exponent[2]);a[j]=(a[j]+c*x**int(exponent[3]))%mod
        while a and not a[-1]:a.pop()
        return a
    def divide(f,g):
        f=f[:];q=[fmpq_poly([])]*max(0,len(f)-len(g)+1)
        inv=g[-1].xgcd(mod)[1]
        while f and len(f)>=len(g):
            k=len(f)-len(g);m=f[-1]*inv%mod;q[k]=m
            for j,v in enumerate(g):f[k+j]=(f[k+j]-m*v)%mod
            while f and not f[-1]:f.pop()
        return q,f
    def gcd(f,g):
        while g:f,g=g,divide(f,g)[1]
        return f
    g=as_poly(rows[0])
    for f in rows[1:]:g=gcd(g,as_poly(f))
    for h in map(as_poly,guards):
        if not h:return
        while len(g)>1:
            a=gcd(g,h)
            if len(a)<=1:break
            g,rem=divide(g,a)
            assert not rem
    assert len(g)==1


def main():
    ctx,rows,guards=equations()
    p,r=ctx.gens()[2:4]
    assert [(int(f.degrees()[2]),int(f.degrees()[3])) for f in rows]==[
        (26,27),(26,22),(23,21),(23,19)]
    g=rows[0].resultant(rows[1],2)
    for f in rows[2:]:g=g.gcd(rows[0].resultant(f,2))
    known=(3*r*r+6*r-7)*(3*r-1)**5*(3*r*r-2*r+1)**5*(
        3*r**3-6*r*r+9*r-4)**12*(12*r**6-48*r**5+95*r**4-104*r**3+78*r*r-36*r+7)**12*(
        4*r**3-3*r*r+2*r-1)**144
    factor,rem=divmod(g,known)
    assert not rem and factor.degrees()[3]==258
    assert factor.factor()[1]==[(factor/factor.leading_coefficient(),1)] or (
        len(factor.factor()[1])==1 and factor.factor()[1][0][1]==1)
    for h in (3*r*r+6*r-7,3*r*r-2*r+1,12*r**6-48*r**5+95*r**4-104*r**3+78*r*r-36*r+7):
        assert len(h.factor()[1])==1 and h.factor()[1][0][1]==1
    x=fmpq_poly([0,1])
    for h in (3*x-1,3*x**3-6*x*x+9*x-4,4*x**3-3*x*x+2*x-1):field_check(rows,guards,h)
    print("Four mixed compatibility minors; the only large common factor is irreducible of degree 258.")
    print("The linear and two cubic exceptional projections have no source satisfying the listed guards.")


if __name__=='__main__':main()
