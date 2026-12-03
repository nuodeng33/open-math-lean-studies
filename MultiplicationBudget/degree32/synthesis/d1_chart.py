"""Single-octic remainder chart for the h=0, unit-q finite-constant component."""
from fractions import Fraction
from h_zero import actual_simple_pole
from bc_common import add,mul,coef,divide,scale,src


def conv(x,y):
    out=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            out[i+j]+=a*b
    return out


def trim_series(y,c,maxj):
    f=[1];W=[1];rad=[1]
    for j in range(1,maxj+1):
        f.append(y[j]-sum(c[i]*f[j-i] for i in range(1,min(j,8)+1)))
        W.append((f[j]-sum(W[i]*W[j-i] for i in range(1,j)))/2)
        if j<=9:rad.append(W[j]-sum(c[i]*rad[j-i] for i in range(1,min(j,8)+1)))
    return W,rad


def primitives(Y,x,s,c2,c1,t,slope=0):
    """Y is reversed (deficits), t is the constant of the shifted octic."""
    head2,head3,head5=Y[2],Y[3],Y[5]
    gamma=(7*head2*head3-8*head5)/15
    A,B=(head2+x)/4,(head3+gamma/x)/4
    k,l=(head2-3*A)/2,(head3-3*B)/2
    chi=A*l+B*k-2*k*l
    g2,g1=A-k,B-l
    C=[t,c1,c2,chi,s,B,A,0,1]
    W,rad=trim_series(Y,C[::-1],17)
    n=rad[9]+(A-k)*rad[7]+(B-l)*rad[6]
    beam=B+slope*A
    theta=-n/beam;w=-W[13]/beam;q=w/theta
    D=W[:13][::-1]
    D[2]-=w;D[1]-=slope*w;D[0]+=w*A
    high=[W[14]-w*(A*A-s-slope*B),W[15]-w*(2*A*B-chi+slope*(A*A-s)),
          W[17]-w*(2*A*chi+2*B*s-3*A*A*B-c1+slope*(2*A*s+B*B-A**3-c2))]
    return C,D,g2,g1,theta,w,q,high


def direction(C,D,g2,g1,g,theta,q,slope=0):
    G=[g,g1,g2,0,1]
    f=conv(G,D);f[10]-=theta;f[9]-=slope*theta
    def monic(p,den):
        z=list(p);v=[0]*(len(z)-len(den)+1)
        for j in reversed(range(len(v))):
            v[j]=z[j+len(den)-1]
            for i,c in enumerate(den):
                z[j+i]-=c*v[j]
        return v,z[:len(den)-1]
    v,r=monic(f,C)
    K=[v[i]-C[i]-(2*q*G[i] if i<5 else 0) for i in range(9)]
    V=K[:5]
    V[0]-=2*q*V[4]
    p=conv(G,V)
    _,b=monic([2*q*u for u in p],C)
    return [r[i]-b[i] for i in (6,5,3)],K,r[7]-b[7],V


def rows(Y,variables,slope=0):
    x,s,c2,c1,t,g=variables
    C,D,g2,g1,theta,w,q,high=primitives(Y,x,s,c2,c1,t,slope)
    low,_,_,_=direction(C,D,g2,g1,g,theta,q,slope)
    return high+low


def main():
    F=Fraction
    G=list(map(F,[-4,3,-3,0,1]))
    C=list(map(F,[-10,11,8,-6,10,1,-7,0,1]))
    q=F(2);mu=F(-4);dd=F(-4)
    U=add(scale(q,C),[0,-2,-2,0,-1])
    f=add(mul(C,scale(1/q,U)),scale(mu,C))
    theta=-coef(divide(f,G)[1],3)/coef(divide(src.mono(10),G)[1],3)
    Q,_=divide(add(f,src.mono(10,theta)),G)
    D=add(Q,[dd]);M=add(D,scale(-1,U))
    Y=mul(C,add(mul(M,M),scale(-1,mul(U,U))))[::-1]
    Cnew=add(C,scale(-2*q,G))
    x=4*C[6]-Y[2];params=[x,Cnew[4],Cnew[2],Cnew[1],Cnew[0],G[0]]
    c,d,g2,g1,th,w,qq,high=primitives(Y,*params[:5])
    low,K,r7,V=direction(c,d,g2,g1,params[-1],th,qq)
    assert Cnew==c and d==add(D,[mu*q]) and qq==q and th==theta and w==q*theta
    assert high+low==[0]*6 and r7==K[3]==0 and K[5:]==[0]*4
    # derivative via finite differences mod 101²; degrees bounded by local
    # rational chart with unit denominators, even when x varies.
    p=101;cols=[]
    for j in range(6):
        a=params[:];a[j]+=p
        diff=rows(Y,a)
        cols.append([int((v/p).numerator)*pow(int((v/p).denominator),-1,p)%p for v in diff])
    det=src.det_mod(cols,p)[0]
    assert det
    print("Shifted octic and D' recovered at q=2, theta=-29/210; 6-by-6 determinant mod 101:",det)


if __name__=="__main__":main()
