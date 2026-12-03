"""True cubic-angle obstructions for the nonzero ninth slope at q=infinity."""
from flint import fmpq_mpoly_ctx


def angular_identity():
    R=fmpq_mpoly_ctx.get(tuple("A B k l s c2 c1 mu U V T4 T3 T2 T1 T0 w2 w3 w4 w5 q".split()))
    A,B,k,l,s,c2,c1,mu,u,v,t4,t3,t2,t1,t0,w2,w3,w4,w5,q=R.gens()
    zero,one=R.constant(0),R.constant(1)
    def get(f,i):return f[i] if i<len(f) else zero
    def add(*f):return [sum((get(g,j) for g in f),zero) for j in range(max(map(len,f)))]
    def scale(c,f):return [c*x for x in f]
    def product(f,g):
        return [sum((x*g[j-i] for i,x in enumerate(f) if 0<=j-i<len(g)),zero) for j in range(len(f)+len(g)-1)]
    def divide(f,g):
        n=max(0,len(f)-len(g)+1);out=[zero]*n;r=f[:]
        for i in reversed(range(n)):
            a=r.pop();out[i]=a
            if a:
                for j in range(len(g)-1):r[i+j]-=a*g[j]
        return out,r
    chi=A*l+B*k-2*k*l
    c=[zero,c1,c2,chi,s,B,A,zero,one]
    W=add(product(c,[mu,l,k,zero,one]),[t0,t1,t2,t3,t4,v,u])
    H,rem=divide(product(c,c),W)
    tail=[w5,w4,w3,w2,zero]+W
    Y=product(c,product(tail,tail))[10:]
    D=add(W,scale(q,c),scale(q*q/2,H))
    V,J=divide(divide(Y,D)[0],D)
    def project(f,i):return f[i]-f[8]*V[i]
    beam=A+B;delta=J[7]-A*J[9]-B*J[10]
    by=(beam*J[10]+delta)/2;bz=(beam*J[9]+delta)/2
    s6=-beam*project(J,6)+2*by*(V[4]-A*A)+2*bz*V[5]
    s5=-beam*project(J,5)+2*by*(V[3]-A*B)+2*bz*V[4]
    n=t3-k*v-l*u
    high=v*by-u*bz+beam*q*(v*rem[10]-u*rem[9])/2
    f=v*s6-u*s5+5*q*high
    def qcoef(z,power):
        return R.from_dict({m[:-1]+(0,):a for m,a in z.to_dict().items() if m[-1]==power})
    d6=A*k*k-A*mu-B*l-k**3-k*s+2*k*mu+l*l+c2
    d5=A*k*l-B*mu-k*k*l-l*s+2*l*mu+c1
    assert f.degrees()[-1]<=2
    assert 2*qcoef(f,2)==beam*(v*d6-u*d5)+2*(v-u)*n
    assert (delta-2*q*n).degrees()[-1]<=0
    # Exact pure-y^2 coefficient after replacing the quadratic shift by
    # X^2+k/2. Verify the high cancellation and the decisive fifth row.
    M,Lrem=divide(D,V)
    N=[k/2,zero,one]
    square=add(divide(product(product(N,N),V),D)[1],product(N,divide(product(N,J),D)[0]))
    assert square[10]==0 and square[9]==-l and square[7]==-A*l
    assert project(square,5)==-Lrem[5]-l*V[4]
    assert Lrem[5]==v and V[4]==s-2*q


def degree_eight():
    R=fmpq_mpoly_ctx.get(tuple('x xi D E gamma P4 P6 P7 P8 P9'.split()))
    x,xi,D,E,g,p4,p6,p7,p8,p9=R.gens();zero,one=R.constant(0),R.constant(1)
    def red(z):
        dic={}
        for key,v in z.to_dict().items():
            d=key[0]-key[1];kk=(max(d,0),max(-d,0),*key[2:]);dic[kk]=dic.get(kk,0)+v
        return R.from_dict(dic)
    A=(D+x)/4;B=(E+g*xi)/4;k=(D-3*A)/2;l=(E-3*B)/2
    chi=red(A*l+B*k-2*k*l);Y=[one,zero,D,E,p4,(7*D*E-15*g)/8,p6,p7,p8,p9]
    C={2:A,3:B,5:chi};root=[one];rho=[one];r=[one]
    for i in range(1,10):
        r.append(red(Y[i]-sum((f*r[i-j] for j,f in C.items() if j<=i),zero)))
        root.append(red((r[i]-sum((root[j]*root[i-j] for j in range(1,i)),zero))/2))
        rho.append(red(root[i]-sum((f*rho[i-j] for j,f in C.items() if j<=i),zero)))
    mu=rho[4];n=red(rho[9]+(A-k)*rho[7]+(B-l)*rho[6]);c2=2*rho[6]/3;c1=2*rho[7]/3
    d6=red(A*k*k-A*mu-B*l-k**3+2*k*mu+l*l+c2)
    d5=red(A*k*l-B*mu-k*k*l+2*l*mu+c1)
    F=red((B+A)*(g*d6-x*x*d5)+2*(g-x*x)*n)
    def coeff(i):return R.from_dict({(0,0,*m[2:]):v for m,v in F.to_dict().items() if m[0]-m[1]==i})
    assert sorted({m[0]-m[1] for m in F.to_dict()})==list(range(-3,6))
    assert coeff(-3)==5*g**4/32 and coeff(5)==5*E/256
    assert F.derivative(9)==g-x*x
    assert red(x**3*F).gcd(x**3*(g-x*x)).is_constant()
    print("Cubic-scale compatibility: Laurent endpoints -3 and 5, general residue extension degree 8.")


if __name__=="__main__":
    angular_identity()
    degree_eight()
