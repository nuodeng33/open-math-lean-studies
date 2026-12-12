"""A chart where the quartic direction is tangent to the prefix."""
from fractions import Fraction as Q
from flint import fmpq_mpoly_ctx
from c_wall_duals import red,reduced
from a_prefix_inverse import src,coef,add,mul,scale

args='t a b m n u v j r s f i c h k o y z8 z6 z5 z4 z3 z2 z1 z0 r12 r8 r4 r2 r1 r0'
ctx=fmpq_mpoly_ctx.get(('X '+args).split())
X,t,a,b,m,n,u,v,j,r,s,f,i,c,h,k,o,y,z8,z6,z5,z4,z3,z2,z1,z0,r12,r8,r4,r2,r1,r0=ctx.gens()


def cf(P,i,idx=0):
    return ctx.from_dict({mm[:idx]+(0,)+mm[idx+1:]:cc for mm,cc in P.to_dict().items() if mm[idx]==i})


def const(P):return P.subs({1:0})


def core():
    e=X**4+a*X**2+b*X
    J=m*X**2+n*X
    def D(p,q):return p*X**10+q*X**9+2*(a*q+b*p)*X**7
    # Cancel the full square up to order t^2, modulo the six free readouts.
    B=e**2*J+J**2-D(m,n)
    bc=cf(B,8)
    B-=bc*e**2
    F=-(cf(B,6)*X**2+cf(B,5)*X)/2
    B+=2*e*F
    ga=t**2*(cf(B,3)-2*j)+t**3*c
    C=e**2+ga*X**3
    T=e*C+e*J+t*D(m,n)/2+t**2*D(u,v)+t*j*X**3
    A=t**2*(-ctx.constant(1)/2+t*r)
    V=e+t*C+A*T+t*J+t**2*F+t**3*(s*X**2+f*X)
    B-=cf(B,3)*X**3
    assert set(mm[0] for mm in B.monoms())<={0,1,2,4}
    N=V**2-C-2*t*T-t**2*(B+bc*C)
    assert all(mm[1]>=3 for mm in N.monoms())
    L=e+h*X**2+k*X
    M=(T+o*C)*L+y*T+z8*X**8+z6*X**6+z5*X**5+z4*X**4+z3*X**3+z2*X**2+z1*X+z0
    R=r12*T+r8*C+r4*X**4+r2*X**2+r1*X+r0
    Y=M**2-i*(N//t**3)+R
    Yw=const(Y)
    H=const(M)**2+i*(e**5+5*e**3*J/2)-2*r*i*e*const(T)+(r12-a*m*i)*const(T)
    assert (Yw-H).degrees()[0]<=10
    return Y,Yw,M,C,T,V
Y,Yw,M,C,T,V=core()


def jac(Y0):
    # The first column is transverse to the chart t=0.
    sample={i:(i**2+7*i+2)%19-9 for i in range(1,32)}
    sample[1]=0
    sample[12]=3
    sample[14]=4
    sample[15]=5
    mat=[]
    for i0 in range(1,32):
        P=Y0.derivative(i0).subs(sample)
        mat.append([red(str(cf(P,j0))) for j0 in range(31)])
    print('sample',list(sample.values()))
    assert src.det_mod(mat,101)[0]==12
    print('transverse determinant 12 mod 101')
    mm,piv=reduced(mat[1:],31)
    assert len(piv)==30
    left=next(ii for ii in range(31) if ii not in piv)
    ell=[0]*31;ell[left]=1
    for row,jj in zip(mm,piv):ell[jj]=-row[left]%101
    print('normal',ell)
    return sample,ell


def mono(j,c=1):return src.mono(j,Q(c))


def sub(U,V):return add(U,scale(-1,V))


def pct(P,sample):
    return [Q(str(cf(P.subs(sample),j0))) for j0 in range(33)]


def recover(S,R,H,p,q,xx):
    # Obstruction to a proposed h=xx from the two residuals of degrees 14,13.
    yy=H/xx
    aa,bb=(p-xx)/4,(q-yy)/4
    G=add(mono(4),[0,bb,aa])
    G2=mul(G,G);G3=mul(G,G2);G4=mul(G,G3);G5=mul(G,G4)
    L=add(G,[0,yy,xx])
    B=sub(S,mul(G3,L))
    B=sub(B,scale(coef(B,12),G3))
    M,N,O=[coef(B,jj) for jj in (10,9,7)]
    oo=((2*bb+yy)*M+(2*aa+xx)*N-O)/(2*H)
    J=[0,N-oo*yy,M-oo*xx]
    F=sub(add(G5,scale(Q(5,2),mul(G3,J))),mul(S,add(mono(4),[0,5*bb-q,5*aa-p])))
    F=sub(F,scale(coef(F,16),S))
    ii=R[15]/(2*H)
    assert coef(F,15)==2*H
    return yy*(R[14]-ii*coef(F,14))-xx*(R[13]-ii*coef(F,13))


def conjugate(sample,ell):
    P=pct(Yw,sample)
    S=list(reversed(src.ssqrt(src.reverse_series(P,32,17))[:17]))
    R=sub(P,mul(S,S))
    p,q=S[14],S[13]
    H=p*q-4*S[11]/3
    xx=Q(sample[14]);yy=Q(sample[15])
    assert H==xx*yy and R[15]==2*H*sample[12]
    assert not recover(S,R,H,p,q,xx)
    U=ell[14]+3*q*ell[11]/4
    W=ell[13]+3*p*ell[11]/4
    other=yy*W/U
    assert red(U) and red(W)
    assert red(ell[16]+4*sample[2]*ell[14]+4*sample[3]*ell[13]+12*sample[2]*sample[3]*ell[11])==0
    assert red(other)==26 and red(recover(S,R,H,p,q,other))==59
    print('second h = 26 rejected with residual 59 mod 101')


def symbolic():
    # Triangular recovery at the eleven missing low coefficients.
    order=[(10,u,2*i),(9,v,2*i),(8,r8,ctx.constant(1)),(7,j,i),
                                (6,s,-2*i),(5,f,-2*i),(3,c,i),(4,r4,ctx.constant(1)),
                                (2,r2,ctx.constant(1)),(1,r1,ctx.constant(1)),(0,r0,ctx.constant(1))]
    for jj,(power,var,pivot) in enumerate(order):
        eq=cf(Yw,power)
        assert eq.derivative(str(var))==pivot
        for _,vv,_ in order[jj+1:]:
            assert not eq.derivative(str(vv))
    E=X**4+a*X**2+b*X
    J=m*X**2+n*X
    mid=const(M)
    P=mid-E**3*(E+h*X**2+k*X)-(o+y)*E**3
    assert [cf(P,jj) for jj in (14,13,12,11,10,9,7)]==[
                0,0,0,0,m+h*o,n+k*o,(2*b+k)*m+(2*a+h)*n+2*(a*k+b*h)*o]
    p,q=4*a+h,4*b+k
    Q0=X**4+(5*a-p)*X**2+(5*b-q)*X
    Q0+=10*a**2-cf(mid,12)-p*(5*a-p)
    S=mid+i*Q0/2-r*i
    assert (Yw-S**2).degrees()[0]==15 and cf(Yw-S**2,15)==2*i*h*k
    F=E**5+5*E**3*J/2-S*Q0
    assert [cf(Yw-S**2-i*F,jj) for jj in (14,13)]==[2*r*i*h,2*r*i*k]
    print('exact square, prefix and eleven low pivots checked')


def inverse(sample):
    from a_prefix_inverse import PrefixInverse
    for sign in [1,-1]:
        # lambda/t^3 = +/- 1/9.
        val={**sample,1:3*sign}
        P,mid,TT,dirV=[pct(pp,val) for pp in (Y,M,T,V)]
        data=[2*val[2],2*val[3],TT[10],TT[9],val[16]+TT[8]]
        inv=PrefixInverse(P,data)
        K=sign*dirV[12]**2/9
        assert inv.hp and inv.hl and K and inv.cubic(K)==0
        au=scale(sign*dirV[12]/9,dirV)
        zeros,actual,back=inv.low(K,au[4])
        assert not any(zeros) and not sub(mid,actual) and not sub(back,au)
        print('native inverse and seven residuals, K =',K,'guards',inv.hp,inv.hl)


if __name__=='__main__':
    symbolic()
    point,covector=jac(Y)
    conjugate(point,covector)
    inverse(point)
