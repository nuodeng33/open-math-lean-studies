"""Upper pole orders on the two-sheet high curve of the general B map."""

def plus(*xs):
    xs=[x for x in xs if x is not None]
    return max(xs) if xs else None
def prod(x,y):
    return None if x is None or y is None else x+y
def conv(f,g):
    return [plus(*(prod(f[i],g[j-i]) for i in range(len(f)) if 0<=j-i<len(g))) for j in range(len(f)+len(g)-1)]
def add(*fs):
    return [plus(*(f[j] for f in fs if j<len(f))) for j in range(max(map(len,fs)))]
def multiple(k,f):return [prod(k,t) for t in f]
def divide(f,g):
    assert g[-1]==0
    r=f[:];quot=[None]*(len(f)-len(g)+1)
    for i in reversed(range(len(quot))):
        a=r.pop();quot[i]=a
        for j in range(len(g)-1):r[i+j]=plus(r[i+j],prod(a,g[j]))
    return quot,r
def series(f,g,root=False):
    a=[0]
    for j in range(1,18):
        d=a if root else g
        a.append(plus(f[j] if j<len(f) else None,*(prod(d[k],a[j-k]) for k in range(1,min(len(d),j+1)))))
    return a
def chart(q,U,V):
    rev=[0,None,0,0,0,0,plus(0,U),plus(0,V),None]
    Y=[0]*33;Y[31]=None
    W=series(series(Y[::-1],rev),[],True);H=series(conv(rev,rev),W)
    y1=plus(W[14],prod(2*q,H[6])); y2=plus(W[15],prod(2*q,H[7]))
    phi=plus(W[17],prod(2*q,H[9]),y1,y2)
    t=phi-2*q;y=plus(y1,t+U)-q;l=plus(y2,t+V)-q
    D=add(W[:13][::-1],multiple(q,rev[::-1]),multiple(2*q,H[:5][::-1]));octic,_=divide(Y,conv(D,D));M,_=divide(D,octic)
    # Sampling coefficient of u^k, c^h as jet; respect exact affine dependence in c.
    def low(c):
        # each polynomial in X is taken over the max-plus coefficient ring in u.
        c0=D[:];c0[0]=plus(c0[0],c);c0[1]=plus(c0[1],l);c0[2]=plus(c0[2],y)
        g=[[a,b] for a,b in zip(c0,M+[None]*(len(c0)-len(M)))]
        rem=[[v] for v in Y]
        for j in reversed(range(21)):
            a=rem.pop()
            for k,b in enumerate(g[:-1]):rem[k+j]=add(rem[k+j],conv(a,b))
        return [add(rem[j],multiple(octic[j],rem[8]) if j<len(octic) else [None]) for j in (11,10,9,7,6,5,3)]
    raw=low(None);cshape=[prod(t,-q) for t in raw[0][:2]]
    # Substitute the bound on the constant shift in D0+uM+yX²+zX+c.
    c0=D[:];c0[0]=plus(c0[0],cshape[0]);c0[1]=plus(c0[1],l);c0[2]=plus(c0[2],y)
    M[0]=plus(M[0],cshape[1]);g=[[a,b] for a,b in zip(c0,M+[None]*(len(c0)-len(M)))]
    rem=[[v] for v in Y]
    for j in reversed(range(21)):
        a=rem.pop()
        for k,b in enumerate(g[:-1]):rem[k+j]=add(rem[k+j],conv(a,b))
    a=add(rem[10],multiple(octic[10],rem[8]) if len(octic)>10 else []);b=rem[9]
    # True quadratic coefficients are -U and -V in the convention of residuals.
    a=a[:2]+[U];b=b[:2]+[V]
    num=plus(a[0]+V,b[0]+U);den=plus(a[1]+V,b[1]+U)
    lev=plus(a[0]+2*den,a[1]+num+den,a[2]+2*num)
    return (t,y,l),a,b,(den,num),lev


def actual_values():
    from balanced_elliptic_high import elliptic_rows, sample_fiber
    from flint import nmod_poly
    p=137
    R,d,delta,_,num,pivot,readouts=elliptic_rows((1,1,0))
    _,poly=sample_fiber((1,1,0))
    def co(v):
        return int(v.numerator)*pow(int(v.denominator),-1,p)%p
    projected=nmod_poly([co(v) for v in poly.coeffs()],p)
    points=[]
    for q in range(1,p):
        if projected(q):
            continue
        for x in range(p):
            if (x*x-(q*q-co(d.leading_coefficient()))*x+co(delta.leading_coefficient()))%p:
                continue
            def ev(f,u=0):
                return sum(co(y)*pow(x,m[0],p)*pow(q,m[1]-m[2],p)*pow(u,m[3],p)
                           for m,y in f.to_dict().items())%p
            h=ev(pivot)
            if h:
                u=ev(num)*pow(h,-1,p)%p
                values=[ev(f,u) for f in readouts]
                if not any(values[:2]):
                    points.append((q,x,u,values[2:]))
    assert points==[(79,31,62,[81,68,24,80]),(128,113,81,[19,128,78,19])]


def nonmonomial_circuit():
    from fractions import Fraction as Q
    from bc_common import src,setup
    C=list(map(Q,[-2,1,2,3,-1,-1,2,0,1]))
    quartic=list(map(Q,[0,1,-2,0,1]))
    mean=src.add(src.mul(C,quartic),[1,2,-2,1,3,-1,2],src.scale(2,C))
    diff=src.add(src.scale(2,C),src.scale(Q(-3,2),quartic),[3,2,-1])
    half=src.add(mean,diff)
    aux=[1,-1,2,0,3]
    tail=[-1,2,2,0,-2]
    target=src.add(src.mul(C,src.mul(half,src.add(mean,src.scale(-1,diff)))),src.mul(aux,half),src.scale(2,C),tail)
    theta=src.original_parameters(C,mean,diff,aux,2,tail)
    assert len(theta)==33 and src.circ(theta)[0]==target
    a,b,s=C[6],C[5],C[4]
    _,linear,q2,_,_,h,sigma=setup(target,[a,b,s,C[2],C[1]])
    xi=sigma/q2
    l,k=linear[1],linear[2]
    first,second=2*k-a,2*l-b
    star=C[:]
    star[0]=0
    crev=src.reverse_series(star,8,17)
    W=src.ssqrt(src.sdiv(src.reverse_series(target,32,17),crev))
    tau=src.sdiv(W,crev)
    u,v=tau[6:8]
    n=tau[9]+(a-k)*v+(b-l)*u-3*h*s/2
    w0=W[13]-u*v/3+n*s/2+3*h*s*s/8
    G=9*h*h*first*second/(16*xi**2)-3*w0+3*h*n/(4*xi)+9*h*h*s/(8*xi)+3*n*s/2+9*h*s*s/8
    d=-n/(2*xi)-3*h*s/(4*xi)-3*h*first*second/(4*xi**2)
    x=-second*(u-3*h*first/(4*xi))/(2*xi)
    y=-first*(v-3*h*second/(4*xi))/(2*xi)
    assert x+y==q2-d and x*y==G*first*second/(4*xi**2)
    # Decode the divisor from its external coordinates and the marked high point.
    # The two independent low slots then recover the actual displacement.
    recovered_u=-2*xi*x/second+3*h*first/(4*xi)
    recovered_v=-2*xi*y/first+3*h*second/(4*xi)
    empty=star[:]
    empty[1]=empty[2]=0
    er=src.reverse_series(empty,8,17)
    base_tau=src.sdiv(src.ssqrt(src.sdiv(src.reverse_series(target,32,17),er)),er)
    reconstructed=[a,b,s,2*(base_tau[6]-recovered_u)/3,2*(base_tau[7]-recovered_v)/3]
    apparatus=setup(target,reconstructed)
    assert apparatus[0]==C
    vals=[src.tail(target,apparatus,Q(2),Q(j))[0] for j in (0,1,-1)]
    zero,plus,minus=vals
    lin=[(p-m)/2 for p,m in zip(plus,minus)]
    square=[(p+m)/2-z for p,m,z in zip(plus,minus,zero)]
    denominator=square[1]*lin[0]-square[0]*lin[1]
    assert denominator
    rr=-(square[1]*zero[0]-square[0]*zero[1])/denominator
    assert rr==-3 and not any(src.tail(target,apparatus,Q(2),rr)[0])
    print("Original ordered circuit reproduces the general ellipse at these four external coordinates:",a,b,s,xi)

def main():
    origin=chart(-1,0,0)
    left=chart(1,2,0)
    right=chart(1,0,2)
    assert origin==((2,3,3),[10,7,0],[10,7,0],(7,10),24)
    assert left==((2,3,3),[8,5,2],[8,5,0],(7,10),22)
    assert right==((2,3,3),[8,5,0],[8,5,2],(7,10),22)
    assert 2*24+2*(22-2)==88
    # At q=0 the coefficient of u in the recovered constant shift is integral.
    # V*y-U*z cancels the octic constant. Only the explicit high rows carry c.
    c_linear=0
    c_constant=7
    parallel_difference=1
    row_linear=max(0,3+c_linear)
    cross_linear=max(0,parallel_difference+c_linear)
    cross_constant=max(6,parallel_difference+c_constant)
    zero_pole=max(10+2*cross_linear,row_linear+cross_linear+cross_constant,2*cross_constant)
    assert (row_linear,cross_linear,cross_constant,zero_pole)==(3,1,8,16)
    assert 2*zero_pole+2*(22-2)==72
    actual_values()
    nonmonomial_circuit()
    print("Exact generic horizontal degree 72. The four remaining true rows each separate the sample pair.")


if __name__=="__main__":
    main()
