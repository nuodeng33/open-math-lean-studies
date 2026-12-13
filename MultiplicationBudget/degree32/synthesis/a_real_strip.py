"""Direct real strip at a common ninth and tenth square-root coefficient."""
import sympy as sp
from a_index_zero import Q,P,z,idx,buildpt,sample,total


def leading():
    H,r,f,z,p,q,k,j,u,v,w=sp.symbols("H r f z p q k j u v w")
    d=z*f**2
    h=2*H-d*q-f*p+j*d*f
    a=p-H/f
    b=q-H/d
    gamma=k-a*H/f-r*H/(d*f)
    # u=N6-Q M10, v=N5-Q M9, w=N3-Q M7+Q*(b M10+a M9)
    n=u+a*r+b*f+gamma*d
    m=v+a*h+b*r+gamma*f
    l=w+b*u+a*v+gamma*h
    X=2*H/f-p
    Y=2*H/d-q
    E=l-Y*n-X*m
    P8=2*n*m
    P6=X*P8+n*E
    P5=Y*P8+m*E
    P3=h*H*P8/(d*f)-b*P6-a*P5+E*l
    s=r*z

    def check(expr,power,shift,want):
        poly=sp.Poly(sp.expand(expr*f**power*z**shift),f,z)
        assert sp.expand(poly.as_expr().subs(f,0)-want)==0

    check(n,1,1,-H*(2*s+1))
    check(m,2,1,-2*H*r)
    check(E,3,2,2*H**2*(3*s+1))
    check(P8,3,4,4*H**2*r*z**2*(2*s+1))
    check(P6,4,4,2*H**3*z*(s-1)*(2*s+1))
    check(P5,5,4,4*H**3*s*(s+1))
    check(P3,6,4,2*H**4*(6*s**2+3*s-1))
    a0,b0,c0,t=sp.symbols("a0 b0 c0 t")
    F=(a0+b0*t)*(6*t**2+3*t-1)-c0*t*(t+1)
    assert sp.expand(sum(k*F.subs(t,i) for k,i in
                         [(6,-1),(8,-sp.Rational(1,2)),(12,0),(1,1)]))==0
    assert sp.Matrix([[F.diff(y).subs(t,i) for y in (a0,b0,c0)]
                      for i in [-1,0,1]]).det()!=0
    print("The four regular columns and the positive four-point identity agree.")


def hankel():
    a,b,c,d,e,h,r=sp.symbols("a b c d e h r")
    mat=sp.Matrix([[b,c,d],[c,d,e]])*sp.Matrix([[-b/a,-c/a],[1,0],[0,1]])
    jac=-2*sp.Matrix([[r,0],[h,r]])*mat*sp.Matrix([[r,h],[0,r]])
    assert sp.cancel(jac[0,0]+2*r**2*(a*c-b*b)/a)==0
    assert sp.cancel(jac.det()-4*r**4*(a*c*e+2*b*c*d-a*d*d-e*b*b-c**3)/a)==0
    print("Hankel pivots for the variables f, d verified.")


def compute(w):
    pt=buildpt(dict(enumerate(sample,7)))
    def slots():
        a=[P([1])]
        for i in range(1,12):
            a.append(((pt[23-i] if i>1 else 0)-z*pt[35-i]/pt[34]-sum((a[j]*a[i-j] for j in range(1,i)),P([])))/2)
        return a
    pt[27]+=4*pt[34]*slots()[9](w)/w**2
    pt[25]+=2*pt[34]*slots()[10](w)/w
    h=slots()
    assert not h[9](w) and not h[10](w)
    print("w",w,"R8",pt[27],"R6",pt[25],"R5cen",pt[24]+2*pt[34]*h[11](w)/w,"real",idx(h[9],1))
    assert h[9].gcd(h[9].derivative()).degree()==0
    assert idx(h[9],1)==1 and h[9].derivative()(w)<0
    pt[25]+=1
    assert total(pt)==(0,[-1,5,4,0,-1,0,-1,-4,-1])
    pt[25]-=1
    return pt,h

def pivots(pt,hh,w):
    h=[p(w) for p in hh[:9]]
    D=[Q(1)]
    for i in range(1,14):
        D.append((pt[23-i] if i>1 else 0)-sum(h[j]*D[i-j] for j in range(1,min(i,8)+1)))
    a,b,c,d,e=D[9:]
    assert a==-2*w*hh[9].derivative()(w)
    h1=a
    h2=a*c-b*b
    h3=a*c*e+2*b*c*d-a*d*d-e*b*b-c**3
    print('Hankel determinants:',h1,h2,h3)
    assert h1 and h2 and h3

def transverse(pt,h,w):
    X=sp.Symbol("X")
    def poly(expr):
        return sp.Poly(expr,X,extension=sp.sqrt(3))
    S=poly(X**16+sum(sp.Rational(str(pt[i+7]))*X**i for i in range(15)))
    r=2*sp.sqrt(3)
    assert pt[34]/w==12
    N=poly(r*sum(sp.Rational(str(h[j](w)))*X**(8-j) for j in range(8)))
    theta=-2*r*sp.Rational(str(h[8](w)))
    M=S+poly(6)
    def diff(dn,db):
        dm=(dn*N).div(S)[0]
        return 2*N*dn-theta*dn-db*N-2*M*dm
    rows=list(range(15,6,-1))+[6,5]
    vs=[diff(poly(X**j),0) for j in range(8,0,-1)]+[diff(poly(0),1),diff(poly(X**10),0),diff(poly(X**9),0)]
    mat=sp.Matrix([[q.nth(j) for q in vs] for j in rows])
    # Every entry has a factor r.
    m=mat.applyfunc(lambda q:sp.simplify(q/r))
    assert m[:9,:9].det() and m.det()
    assert (m[9:,9:]-m[9:,:9]*m[:9,:9].inv()*m[:9,9:])[0,1]
    R=M**2-S**2-N**2+theta*N
    assert all(R.nth(i)==sp.Rational(str(pt[19+i])) for i in range(6,16))

    print("Full derivative at the exact center, including the two low pivots, verified.")


if __name__=="__main__":
    leading()
    hankel()
    w=Q(-1,4)
    pt,h=compute(w)
    pivots(pt,h,w)
    transverse(pt,h,w)
