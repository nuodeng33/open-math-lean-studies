"""A orientation over the Y3 pencil: boundary pivots and volume order."""
import sympy as sp
from a_quadratic_endpoint import sub,ke,phys,solve,v,x,o,zz
from a_uniform_axis import r,q
from a_linear_head import terms,inverse,G1,norm,zero,one,l,w,R


def quadratic():
    y=v[5]
    rows=[sub(pp,{1:-1-2*x+y,3:o+x}) for pp in ke[:7]]
    wt={**phys,0:2,5:4,35:12,38:3,34:5}
    init={2:zz,4:zz}
    vals,rr,_=solve(rows,wt,17,init,[[-o/2,zz],[zz,-o/2]])
    assert not any(vals[0][:3]) and not any(vals[1][:6])
    cs=[rr[2],[2*a+b for a,b in zip(rr[2],rr[3])],rr[4],rr[5],
        [a-2*b for a,b in zip(rr[6],rr[4])]]
    deg=[11,13,15,15,17]
    for row,d in zip(cs,deg):
        assert not any(row[:d])
    head=[row[d] for row,d in zip(cs,deg)]
    # All powers descend after factoring out their indicated lowest order.
    wt.update({2:3,4:6})
    for pp,d in zip(rows,[3,6,11,13,15,15,17]):
        assert all((sum(mm[j]*k for j,k in wt.items())-d)%2==0 for mm in pp.monoms())
    assert vals[0][3]==(v[20]-q)/4
    f=head[2]//(v[20]-q)
    assert head[2]==(v[20]-q)*f
    piv=[28,26,24,22]
    assert not any(f.derivative(j) for j in piv)
    assert f.derivative(27)==r/2
    for i,j,sl in [(0,28,r),(1,26,r),(3,24,-2*r),(4,22,-2*r)]:
        assert head[i].derivative(j)==sl
        assert all(not head[i].derivative(k) for k in piv if k<j)
    print("Five quadratic endpoint rows, two reduced components and four pivots checked.")

def linear():
    # The degree one solution using the actual first five rows.
    rhs=[]
    for f in G1[:5]:
        rhs.append(norm(sum((p*(-1)**key[1]*(-2*l)**key[2]
                     for key,p in terms(f) if key[0]==1 and sum(key[3:])==0),zero)))
    inv=inverse()
    assert -norm(sum((aa*bb for aa,bb in zip(inv[3],rhs)),zero))==w*R[15]/4
    print("Linear head: leading coefficient of a is r/(4L).")


def volume():
    rho,k,s,X,Y,H,b,U,W,G=sp.symbols("rho k s X Y H b U W G")
    K=rho**12*k
    L=1+s*X
    U=-1-2*s*X+s**2*Y
    source=sp.Matrix([K/rho**8,K*U/rho**14,K*W/rho**15,
                      K*L/rho**12,K**2*G/rho**24,b,1/s])
    mat=source.jacobian([W,G,X,Y,b,k,s])
    mat[:,6]+=source.diff(rho)*rho/(2*s)
    score=sp.cancel((K**26/rho**344)/mat.det()/(K/rho**8)**12/
                    (K*U/rho**14)*rho**(11+13+15+15+17))
    assert sp.cancel((score*U*s**4/k**8).subs(s,rho**2)) in (1,-1)
    print("Quadratic endpoint Jacobian multiplier is a unit times t^(-4).")



def shifted_identity():
    # Compare each of the three relevant coefficients before taking limits.
    X,A,B,C,d,f,h,t,r,s,u,w,l,a,b,j=sp.symbols("X A B C d f h t r s u w l a b j")
    T=X**12+(d/t)*X**10+(f/t)*X**9+(h/t)*X**7+u*X**6+w*X**5+l*X**3
    c=X**8+A*X**6+B*X**5+C*X**3
    e=X**4+a*X**2+b*X
    N=t*T+r*c
    M=(T+s*c)*e+j*T
    def at(P,i):
        return sp.expand(P).coeff(X,i)
    g=at(M,12)-d*a/t-r/t
    V=r-t*s
    e5=at(N,5)+a*h+b*r+g*f-t*at(M,9)
    e3=at(N,3)+b*at(N,6)+a*at(N,5)+g*h-t*at(M,7)
    assert not sp.cancel(e5-V*(B+b-f/t))
    assert not sp.cancel(e3-V*(C+b*A+a*B-h/t))
    print("Two simultaneous-scale cancellations verified.")


if __name__=="__main__":
    quadratic()
    linear()
    volume()
    shifted_identity()
