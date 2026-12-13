"""J44E. Tilted sections, pole charges and end transfer. python-flint 0.9.0."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mpoly_ctx as Ctx
import sys
if not __debug__: raise RuntimeError("enable assertions")

def det3(rows):
    (a,b,c),(d,e,f),(g,h,i)=rows
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)

def symbols():
    ctx=Ctx.get('u w d H x y z j p q a b t'.split())
    u,w,d,H,x,y,z,j,p,q,a,b,t=ctx.gens()
    c=d+(q+b)*u+(p+a)*w
    r6,r5,r3=x+j*u,y+j*w,z+j*c
    E4=2*w*r6-d*H-2*u*w*j
    E5=2*u*r5-2*w*r6
    E6=2*(u*r3-c*r6)
    L=u*y+w*x-d*H
    D=u*y-w*x
    C=(u*u+w*w)*z-c*(u*x+w*y)
    assert D==E5/2 and L==E4+D
    assert u*C==(u*u+w*w)*E6/2-c*w*D
    assert C-(u*u+w*w)*(z-(q+b)*x-(p+a)*y)+d*(u*x+w*y)==((p+a)*u-(q+b)*w)*D
    assert det3([[1,(1+t)/2,0],[0,ctx.constant(1)/2,0],[0,-c*w/2,(u*u+w*w)/2]])==(u*u+w*w)/4
    anchors=[[f.derivative(i).subs({0:0,1:0,3:0}) for i in (0,1,3)] for f in (L+t*D,D,C)]
    assert det3(anchors)==d**2*(x*x+y*y)
    assert ((p+a)*u-(q+b)*w)*D== (u*u+w*w)*((q+b)*x+(p+a)*y)-(c-d)*(u*x+w*y)
    assert (u*u+w*w)*((u*y+w*x)-d*H)+(w*w-u*u)*D==2*u*w*(u*x+w*y)-d*H*(u*u+w*w)
    # k tangent at every point of the tilted cut; n x m and its planar projection.
    v=z-(q+b)*x-(p+a)*y
    k=[(1+t)*y,(1-t)*x,-H]
    assert k[0]*u+k[1]*w+k[2]*d==L+t*D
    assert k[0]*x+k[1]*y+k[2]*v==2*x*y-H*v
    assert det3([[g.derivative(i) for i in (3,4,5)] for g in k])==1-t*t
    assert (w*v-d*y)**2+(d*x-u*v)**2+D*D != 0
    assert (u*u+w*w)*((w*v-d*y)**2+(d*x-u*v)**2+D*D)==((u*u+w*w)*v-d*(u*x+w*y))**2+(u*u+w*w+d*d)*D*D
    print('Tilt and ray coordinates: ordinary and W orientations, shear and weighted cut passed.')

def universal():
    names=['K','u','w','l','g','b','a']+['S'+str(i) for i in range(15)]+['R'+str(i) for i in range(3,16)]
    ctx=Ctx.get(names)
    K,u,w,l,g,b,a,*vars=ctx.gens()
    o=ctx.constant(1); v=ctx.constant(0)
    S=vars[:15]+[v,o]; R=[v]*3+vars[15:]
    e=[v,b,a,v,o]
    def mul(f,g):
        r=[v]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                if x and y:r[i+j]=r[i+j]+x*y
        return r
    def add(*args):
        z=[v]*max(map(len,args))
        for f in args:
            for i,t in enumerate(f):z[i]=z[i]+t
        return z
    def sc(c,f):return [c*x for x in f]
    def div(f,g):
        assert g[-1]==1
        r=list(f);q=[v]*(len(f)-len(g)+1)
        for j in range(len(q)-1,-1,-1):
            k=r[j+len(g)-1];q[j]=k
            if k:
                for i,x in enumerate(g):
                    if x:r[j+i]=r[j+i]-x*k
        return q,r[:len(g)-1]
    e2=mul(e,e)
    Z,r=div(S,e2);B=r[7]
    T=div(S,mul(e,e2))[1][-1]
    D=div(S,e)[0]
    for i in (0,1,2,4):Z[i]=D[i]=v
    L=T*l-(K*B+R[15])/2
    p,q=S[14]-4*a,S[13]-4*b
    d=L-q*u-p*w
    c=L+b*u+a*w
    F=add(sc(K,D),sc(-l,Z));F[6]+=u;F[5]+=w;F[3]+=c
    J,rest=div(mul(F,F),S)
    Q0=[v]*5;Q0[4]=g
    for i,t in [(1,b),(2,a)]:
        Q0[i]=t*g+K**3*(S[12+i]-4*t)/8-(rest[12+i]+K*R[12+i])/2
    sh=sc(o/2,J);sh[0]+=g-K**3/8
    U=add(sc(K,F),Q0)
    r=add(sc(K**3,R),sc(-2*K*K,mul(S,sh)),sc(-K,mul(sh,sh)),mul(U,U))
    assert not any(r[13:])
    pi=lambda i:r[i]-D[i]*r[12]
    j=r[12]//K;assert K*j==r[12]
    H=pi(8)+l*j
    x,y,z=[pi(i)-Z[i]*pi(8)-j*t for i,t in ((6,u),(5,w),(3,c))]
    EE=[r[11]//K**2,pi(10)//K,pi(9)//K,pi(7)//K,2*w*x-d*H,2*(u*y-w*x),2*(u*z-c*x)]
    assert [EE[0]*K**2,*[K*i for i in EE[1:4]]]==[r[11],pi(10),pi(9),pi(7)]
    EE[3]-=2*b*EE[1]+2*a*EE[2]
    assert [f.derivative(4) for f in EE[:4]]==[0,2*u,2*w,2*L]
    Kp=[K,K*K,K*K,K*K,K**3,K**3,K**3,K**3]
    labels=[30,29,28,26,27,25,24,22]
    for i,f in enumerate([*EE[:4],H,x,y,z]):
        assert f.derivative(labels[i])==Kp[i]
        assert not any(f.derivative(k) for k in labels[i+1:])
    assert d.derivative(34)==-o/2
    assert EE[0].derivative(3)==-2*L
    assert H.derivative(4).derivative(4)==2
    print("Raw A shifted equations: four g derivatives, n=0 omission and eight exact target pivots passed.")

    # At W compute the exact orientation on the sample from a-critical-potential.md.
    from flint import fmpq_mat
    pt={i:Q(1) for i in range(len(names))}
    pt[1]=pt[2]=Q(0)
    def ev(f):return f.subs(pt).leading_coefficient()
    rawrows=[*EE[:4],u,w,H]
    for eq,idx in zip([*EE[:4],H],[30,29,28,26,27]):
        pt[idx]-=ev(eq)/ev(eq.derivative(idx))
    assert all(not ev(f) for f in rawrows)
    assert [pt[i] for i in (30,29,28,26,27)]==[Q(-1,4),Q(-5,2),Q(-2),Q(2),Q(5,8)]
    assert ev(L)==2
    mat=fmpq_mat([[ev(f.derivative(i)) for i in range(7)] for f in rawrows])
    assert mat.det()==-Q(90221,64)
    Lam=u*y+w*x-d*H;DD=u*y-w*x
    CT=(u*u+w*w)*(z-(q+b)*x-(p+a)*y)-d*(u*x+w*y)
    jac=fmpq_mat([[ev(f.derivative(i)) for i in range(7)] for f in [*EE[:4],Lam,DD,CT]])
    assert jac.det()==mat.det()*ev(d)**2*(ev(x)**2+ev(y)**2)!=0
    print("W sample recovered: full -90221/64 minor and polar weight independently checked.")
    if '--cross' in sys.argv:
        from model import forms
        rows,_=forms(False,True)
        rows[3]-=2*b*rows[1]+2*a*rows[2]
        assert rows==EE
        print("Unspecialized seven-row cross against upstream model.forms(False, True) passed.")
symbols();universal()

X=P([0,1]);O=X**0;E=(0,1,2,4)
def pos(F):
    m=F.degree()//2; g=X**m
    for i in reversed(range(m)):g+=(F-g*g)[m+i]*X**i/2
    assert (F-g*g).degree()<m
    return g
def clean(F):return F-sum((F[i]*X**i for i in E),0*X)
def raw(s):
    A,B,ch,d,f,t6,t5,t3,a,b,om,g0,v8,v6,v5,v4,v3,v2,v1,v0,q0,j,h4,h2,h1,rr,k=s
    D8=X**8+A*X**6+B*X**5+ch*X**3
    T12=X**12+d*X**10+f*X**9+(ch+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
    e=X**4+a*X**2+b*X
    M=(T12+om*D8)*e+g0*T12+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
    N=q0*T12+j*D8+h4*X**4+h2*X**2+h1*X
    Y=M*M-N*N+rr*T12+k*D8
    if '--cross' in sys.argv:
        import a_orientation as ao
        y0=ao.ordered([ao.QQ(int(t.p),int(t.q)) for t in s]+[ao.QQ(0)]*4)[0]
        assert Y==P([Q(t.numerator,t.denominator) for t in y0])
    S=pos(Y);R=Y-S*S
    Z=clean(S//(e*e));D=clean(S//e)
    K=q0*q0;V=q0*j-K*om
    assert K*V
    u=V*(A-Z[6]);w=V*(B-Z[5]);l=K*D[8]-q0*j;g=K*q0*N[4]
    T=(S%(e**3))[11];B0=(S%(e*e))[7];L=T*l-(K*B0+R[15])/2
    p=S[14]-4*a;q=S[13]-4*b
    d=L-q*u-p*w;c=L+b*u+a*w
    assert V*d==2*u*w and T12==D-D[8]*Z-om*(D8-Z)
    F=K*D-l*Z+u*X**6+w*X**5+c*X**3
    J0,rest=divmod(F*F,S)
    Q0=g*e+sum((K**3*(S[12+i]-4*e[i])/8-(rest[12+i]+K*R[12+i])/2)*X**i for i in [1,2])
    assert K*F+Q0==K*q0*N
    assert S+(J0/2+g-K**3/8)/K==M
    r=K**3*(Y-M*M+N*N)
    P0=r-D*r[12];R0=P0-Z*P0[8]
    assert not any(P0[i] for i in [11,10,9,7])
    J=r[12]/K;H=P0[8]+l*J
    x=R0[6]-J*u;y=R0[5]-J*w;z=R0[3]-J*c
    assert clean(r-J*F)==H*Z+x*X**6+y*X**5+z*X**3
    assert (x,y,z)==(H*u/V,H*w/V,H*c/V)
    assert not u*y-w*x and not u*y+w*x-d*H
    assert not (u*u+w*w)*z-c*(u*x+w*y)
    # Recenter 8,6,5 while keeping 3; then z changes to z but the product is exact through 5.
    G=Y-(H*Z+x*X**6+y*X**5)/K**3
    NN=N-J*q0/(2*K**3)
    assert (G-(M+NN)*(M-NN)).degree()<=4
    assert NN[7]==q0*(S[11]-a*(S[13]-b)-b*(S[14]-a))
    return (K,u,w,l,g,b,a,*[S[i] for i in range(15)],*[R[i] for i in range(3,16)])

for t in range(1,17):
    s=[Q(3*((11*i+17*t+5*i*t+i*i+3*t*t)%23-11)+1,1+(i+2*t)%4) for i in range(27)]
    if t in [14,15,16]:
        if t!=15:s[0]=s[3]-s[8]
        if t!=14:s[1]=s[4]-s[9]
    vals=raw(s)
    if '--cross' in sys.argv:
        import a_orientation as ao
        assert not any(f.subs(dict(enumerate(vals))) for f in ao.ee)
print("16 exact ordered A recoveries including zero shifts, product intercept and all low residuals passed.")
if '--cross' in sys.argv:print("Every ordered coefficient and the upstream shifted rows cross-checked.")
