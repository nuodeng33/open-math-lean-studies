"""The rational shape-II point at the quartic half resonance; epsilon=1/D8."""
from quartic_singular_thirteen import Rational as F
from flint import nmod_poly,nmod_mat
def native(coords,eps):
    B,hs,U,V,c,R,g,j,d,x=coords;theta=eps*x
    one,zero=F(1),F()
    P=F(1);Q=F(1);W=F(-30);S=8*P;T=8*Q;Y27=56*P*Q+W
    b=B-2*Q;a=(3*x*hs-W)/(30*b);A=2*P+a;k=P-3*a/2;l=Q-3*b/2
    chi=W/3+5*a*b/2+P*B+Q*A-2*P*Q;H=hs*x
    def at(f,i):return f[i] if 0<=i<len(f) else zero
    def add(*fs):return [sum((at(f,i) for f in fs),zero) for i in range(max(map(len,fs)))]
    def scale(h,f):return [h*z for z in f]
    colors=[0,3,2,5]
    def tag(i,j):return theta**((colors[i%4]+colors[j%4]-colors[(i+j)%4])//4)
    def mul(f,g,n,rev=False):
        return [sum((y*at(g,k-i)*tag(-i if rev else i,i-k if rev else k-i) for i,y in enumerate(f) if 0<=k-i<len(g)),zero) for k in range(n+1)]
    def series(f,g,n,square=False):
        ret=[one]
        for i in range(1,n+1):
            L=ret if square else g
            v=at(f,i)-sum((L[j]*ret[i-j]*tag(-j,j-i) for j in range(1,min(len(L),i+1))),zero)
            ret.append(v/2 if square else v)
        return ret
    def div(f,D):
        rem=f[:];quo=[zero]*(len(f)-12)
        for i in reversed(range(len(quo))):
            h=rem[i+12];quo[i]=h
            for j,c in enumerate(D[:-1]):rem[i+j]-=h*c*tag(i,j)
        return quo,rem[:12]
    raw=[F((13+7*i+3*i*i)%97) for i in range(33)];raw[32]=one;raw[31]=raw[10]=zero
    raw[30]=S;raw[29]=T;raw[27]=Y27
    Y=[y*theta**((32-i-colors[i%4])//4) if i!=31 else zero for i,y in enumerate(raw)]
    def star(c2,c1):
        C=[one,zero,A,B,one,chi,c2,c1,zero]
        wm=series(series(Y[::-1],C,17),[],17,True);t=series(wm,C,17)
        return C,wm,t,series(mul(C,C,17,True),wm,17)
    tau=star(zero,zero)[2];C,wm,t,Hr=star(2*(tau[6]-U*x)/3,2*(tau[7]-V*x)/3)
    w=x-wm[4]
    e2=-wm[14]-w*w*Hr[6]/2;e1=-wm[15]-w*w*Hr[7]/2
    # n and W0: unscaled high formulas at s=T6=T5=0, keeping true A,B.
    phi=wm[17]+w*w*Hr[9]/2-l*e2-k*e1
    def constant_prefix(c2,c1):
        C=[one,zero,A,B,zero,chi,c2,c1,zero]
        rat=[];wm=[];t=[]
        for i in range(14):
            rat.append(raw[32-i]-sum((z*rat[i-n] for n,z in enumerate(C[1:],1) if n<=i),zero))
            wm.append(one if not i else (rat[i]-sum((wm[n]*wm[i-n] for n in range(1,i)),zero))/2)
            t.append(wm[i]-sum((z*t[i-n] for n,z in enumerate(C[1:],1) if n<=i),zero))
        return t,wm
    tmp,_=constant_prefix(zero,zero)
    tm,cm=constant_prefix(2*tmp[6]/3,2*tmp[7]/3)
    nn=tm[9];baseW=cm[13]
    high1=hs*(w*w-F(3)/4)+2*baseW*eps**2*x+2*U*V*x/3-nn*eps
    high2=phi-c*(nn*eps+3*hs/2+(2*k-A)*V+(2*l-B)*U)/2
    M=add(wm[:13][::-1],scale(w,C[::-1]),scale(w*w/2,Hr[:5][::-1]))
    D=M[:];D[4]=R;D[1]=l*R+j;D[2]=k*R+g;D[0]=zero
    high3=w*(D[2]-M[2]-k*(D[4]-M[4]))-e2-c*U/2
    high4=w*(D[1]-M[1]-l*(D[4]-M[4]))-e1-c*V/2
    qr,er=div(Y,D);vv,jj=div(qr,D)
    re=add(scale(x,er),scale(-d,jj))
    re=add(re,scale(-re[8],C[::-1]))
    out=[]
    for i in (6,3,5,9,7,11):
        if i in (6,3,5,11):out.append(re[i]/x)
        else:out.append(re[i])
    return [high1,high2,high3,high4]+out,-re[10]


def support_and_centre():
    from flint import fmpq_mpoly_ctx
    from quartic_scale_jet import div_monic_z,coeff
    R=fmpq_mpoly_ctx.get(('z','r','b0','u','v','A','B','k','l','D7','T27','chi'))
    z,r,b0,u,v,A,B,k,l,h,Y27,chi=R.gens()
    d=z**3+r*z+b0;q,rem=div_monic_z(R,z**8,d);beta=coeff(R,rem,0,2)
    E=(A+k)*z*z+k*r+u;O=(B+l)*z*z+l*r+v
    qe,er=div_monic_z(R,(3*A+2*k)*z**7-E*q,d)
    qo,orr=div_monic_z(R,(3*B+2*l)*z**7-O*q,d)
    _,mx=div_monic_z(R,Y27*z**6-h*z*q-E*qo-O*qe,d)
    slots=[coeff(R,er,0,1)-A*beta,coeff(R,mx,0,0)-chi*beta,
           coeff(R,orr,0,1)-B*beta,coeff(R,mx,0,2)]
    assert all(not f.derivative(2).subs({2:0}) for f in slots)
    # At epsilon=0 keep the full coefficient of x before taking x=0.
    C=fmpq_mpoly_ctx.get(('z','x','b0','P','Q','a'));z,x,t,P,Q,a=C.gens();one=C.constant(1);zero=C.constant(0)
    b=-2*Q;U=12*a;V=-12*b
    A=2*P+a;B=zero;k=P-3*a/2;l=Q-3*b/2;H=56*P*Q-30*a*b;chi=-15*a*b/2+P*B+Q*A-2*P*Q;D7=chi+A*l+B*k
    r=7*one/3;g=8*a;j=zero
    d=z**3+x*z*z+r*z+t
    qo,rem=div_monic_z(C,z**8,d);beta=coeff(C,rem,0,2)
    de=(A+k)*z*z+x*(A+U/3)*z+k*r+g
    do=(B+l)*z*z+x*(B+V/3)*z+l*r+j
    dd=D7*z+x*(chi+(l*U+k*V)/3)
    qe,re=div_monic_z(C,8*P*z**7-de*qo,d);qu,ro=div_monic_z(C,8*Q*z**7-do*qo,d)
    qm,rm=div_monic_z(C,H*z**6-dd*qo-de*qu-do*qe,d)
    raw=[coeff(C,re,0,1)-beta*A,coeff(C,rm,0,0)-beta*chi,coeff(C,ro,0,1)-beta*B,coeff(C,ro,0,2),coeff(C,rm,0,1),coeff(C,rm,0,2),coeff(C,re,0,2)]

    for i,f in enumerate(raw):
        assert not f.derivative(2).derivative(2)
        d0=-r*r/6
        if i in (0,1,2,5):
            value=f.subs({2:0,1:0})+d0*f.derivative(2).derivative(1).subs({2:0,1:0})
        else:
            value=d0*f.derivative(2).subs({2:0,1:0})
        assert value==(-392*a/27 if i==6 else 0)
    print("Four universal constant-shift columns vanish along x=0, and the six divided remainders recapture the exact centre.")


def main():
    support_and_centre()
    F.prime=19;eps=F(nmod_poly([0,1],19))
    centre=list(map(F,[0,0,-6,24,F(1)/3,F(7)/3,-4,0,-F(49)/54,0]))
    # A reference lift with nonzero x permits exact rational function
    # division by x. The preceding universal argument proves regularity.
    centre[-1]=eps
    f,y=native(centre,eps)
    assert all(v.value()>=1 for v in f) and y.value()==0 and y.coefficient(0)==4
    cols=[]
    for i in range(10):
        p=centre[:];p[i]+=eps
        ff,_=native(p,eps)
        assert all(v.value()>=1 for v in ff)
        cols.append([(b-a).coefficient(1) for a,b in zip(f,ff)])
    jac=nmod_mat(list(map(list,zip(*cols))),19)
    assert int(jac.det())==2
    for i in (1,2):
        f,_=native(centre,eps)
        step=jac.solve(nmod_mat([[-v.coefficient(i)] for v in f],19))
        centre=[v+int(step[j,0])*eps**i for j,v in enumerate(centre)]
        ff,_=native(centre,eps)
        assert all(v.value()>=i+1 for v in ff)
    assert centre[-1].coefficient(1)==3 and centre[1].coefficient(2)==2
    print("Native jacobian determinant 2 mod 19, x/epsilon has residue 3, H has nonzero quadratic coefficient 2.")


if __name__=='__main__':main()
