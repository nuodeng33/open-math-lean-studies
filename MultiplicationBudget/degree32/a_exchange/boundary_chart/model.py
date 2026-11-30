"""Universal fourth-stage supports with all actual target coefficients left symbolic."""
from flint import fmpq_mpoly_ctx
from polynomial import minus, times, mul, div, residue, plus


def forms(changes=True,extra=False):
    minimum=3 if extra else 5;nm=('K','u','w','l','g','b','a',*[f'S{i}' for i in range(15)],*[f'R{i}' for i in range(minimum,16)])
    ctx=fmpq_mpoly_ctx.get(nm);X=list(ctx.gens());K,u,w,l,g,b0,a=X[:7];one=ctx.constant(1);zero=ctx.constant(0);S=[*X[7:22],zero,one];R=[zero]*minimum+X[22:];b=b0+S[13]/4 if changes else b0;y=[zero,b,a,zero,one];yy=mul(y,y)
    Z,Brem=div(S,yy);D,Mrem=div(S,y);T=residue(S,mul(y,yy));B=Brem[-1];M=Mrem[-1];eta=R[15]/2;A=residue(mul(y,R),S)/2;p=S[14]-4*a;q=S[13]-4*b
    for j in [0,1,2,4]:Z[j]=D[j]=zero
    if changes:u=u-K*D[6];w=w+q*l/2
    L=T*l-K*B/2-eta;quad=2*u*w-T*l*l+(K*B+2*eta)*l-T*K**3/4-K*K*M+2*K*A
    Un=minus(times(K,D),times(l,Z));Un[6]+=u;Un[5]+=w;Un[3]+=L+b*u+a*w
    def conv(A,B,n):return sum((A[i]*B[n-i] for i in range(max(0,n+1-len(B)),min(n+1,len(A)))),zero)
    J=[zero]*9
    for j in reversed(range(9)):J[j]=conv(Un,Un,16+j)-conv(J,S,16+j)
    Q=[zero]*5;Q[4]=g
    for j,c in [(2,a),(1,b)]:Q[j]=c*g+K**3*(S[12+j]-4*c)/8-(conv(Un,Un,12+j)-conv(J,S,12+j))/2-K*R[12+j]/2
    sh=times(one/2,J);sh[0]+=g-K**3/8;Hu=plus(times(K,Un),Q)
    r={j:K**3*R[j]-2*K*K*conv(S,sh,j)-K*conv(sh,sh,j)+conv(Hu,Hu,j) for j in ([3] if extra else [])+[5,6,7,8,9,10,12]};pi=lambda j:r[j]-D[j]*r[12];kk=(K*pi(8)+l*r[12])*(L-q*u-p*w)+2*u*w*r[12]
    f=[quad,pi(10),pi(9),pi(7),2*K*w*(pi(6)-Z[6]*pi(8))-kk,2*K*u*(pi(5)-Z[5]*pi(8))-kk]
    def clean(t):
        sup=t.to_dict();lo=list(map(min,zip(*(k[:6] for k in sup))));mon=one
        for v,d in zip(X,lo):mon*=v**d
        return t//mon
    f=list(map(clean,f));f[-1]=clean(f[-1]-f[-2]);
    if extra:f.append(clean(2*(u*(pi(3)-Z[3]*pi(8))-(L+b*u+a*w)*(pi(6)-Z[6]*pi(8)))))
    return f,nm
