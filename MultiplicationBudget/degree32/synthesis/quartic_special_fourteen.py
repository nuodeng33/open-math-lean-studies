"""The second nonunit-prefix cubic angular point, in the original 1/T6 scale."""
from flint import nmod_poly,nmod_mat
from quartic_singular_thirteen import Rational


def native(params):
    # x=(A-Y30/4)/T6; target values are all exact rationals.
    Z=Rational
    B,H,S,w,k5,c0,r,g,j,d=params
    x=Z(nmod_poly([0,1],Z.prime))
    s=S/x**2;q=w*s
    yy=list(map(Z,[(13+7*n+3*n*n)%97 for n in range(33)]))
    yy[32]=Z(1);yy[31]=yy[10]=Z(0);yy[30]=yy[29]=Z(8);yy[27]=Z(26)
    b=B-2;a=(3*H*x*x+30)/(30*b);A=2+a
    k=(yy[30]-3*A)/2;l=(yy[29]-3*B)/2
    d10=A+k;d9=B+l
    chi=(yy[27]-4*A*d9-4*B*d10+4*A*B-2*d10*d9)/3
    h=chi-A*l-B*k+2*k*l
    def series(c2,c1):
        c=[Z(1),Z(),A,B,s,chi,c2,c1]+[Z()]*10
        rat=[];wm=[];t=[];hh=[]
        for i in range(18):
            rat.append(yy[32-i]-sum((rat[i-j]*c[j] for j in range(1,i+1)),Z()))
            wm.append(Z(1) if not i else (rat[i]-sum((wm[j]*wm[i-j] for j in range(1,i)),Z()))/2)
            t.append(wm[i]-sum((t[i-j]*c[j] for j in range(1,i+1)),Z()))
            hh.append(sum((c[j]*c[i-j] for j in range(i+1)),Z())-sum((hh[i-j]*wm[j] for j in range(1,i+1)),Z()))
        return c,wm,t,hh
    k6=a/x;k5=k5/x
    tau=series(Z(),Z())[2]
    c,wm,t,hh=series(2*(tau[6]-k6)/3,2*(tau[7]-k5)/3)
    sig=-(t[9]+k*t[7]+l*t[6])/2
    e2=-wm[14]-q*q*hh[6]/2;e1=-wm[15]-q*q*hh[7]/2
    constant=c0/x**5
    original=[wm[12-i]+(q*c[8-i] if i<=8 else Z())+(q*q*hh[4-i]/2 if i<=4 else Z()) for i in range(13)]
    D=original[:];D[4]=r/x**5
    D[2]=k*D[4]+g/x**4;D[1]=l*D[4]+j/x**4;D[0]=Z()
    high=[(h*q*q+2*wm[13])*x**2,(wm[17]+q*q*hh[9]/2-l*e2-k*e1+sig*constant)*x**6,
          (q*(D[2]-original[2]-k*(D[4]-original[4]))-e2-constant*k6/2)*x**6,
          (q*(D[1]-original[1]-l*(D[4]-original[4]))-e1-constant*k5/2)*x**6]
    def div(F):
        rem=F[:];quo=[Z()]*(len(F)-12)
        for n in range(len(F)-1,11,-1):
            quo[n-12]=rem[n]
            for i in range(12):rem[n-12+i]-=rem[n]*D[i]
        return quo,rem[:12]
    first,E=div(yy);VV,J=div(first)
    rr=[d*e-m/x**9 for e,m in zip(E,J)]
    for i,slot in ((6,A),(5,B),(3,chi)):rr[i]-=slot*rr[8]
    low=[rr[i]*x**n for i,n in ((6,15),(3,15),(5,15),(9,13),(7,13),(11,9))]
    return high+low,-rr[10]*x**13
def support():
    from quartic_zero_quintic import native_support
    _,rr=native_support(include_tenth=True)
    for i,d,n in [(0,6,15),(1,6,15),(3,6,15),(2,5,13),(4,5,13),(5,4,9),(6,5,13)]:
        excess=set()
        for e in rr[i].to_dict():
            ht,p,r,g,j=map(int,e[:5])
            power=d-ht-p-2*(r+g+j)
            assert power in (0,3)
            weight=3*power+2*p+5*r+4*(g+j)
            if weight>n:excess.add((ht,p,r,g,j))
        expected={0:{(0,1,1,0,0)},1:{(0,1,1,0,0)},3:{(0,1,1,0,0)},5:{(0,1,0,0,0)}}
        assert excess==expected.get(i,set())


def main():
    support()
    p=37;Z=Rational;Z.prime=p;x=Z(nmod_poly([0,1],p))
    w=35
    assert not (4*w**3+5*w+5)%p and (12*w*w+5)%p
    point=list(map(Z,[0,0,2,35,2,1,8,13,33,0]))
    base,y=native(point)
    assert all(f.value()>=1 for f in base) and y.value()==0 and y.coefficient(0)==9
    columns=[]
    for i in range(10):
        v=point[:];v[i]+=x;f,_=native(v)
        assert all(h.value()>=1 for h in f)
        columns.append([(h-g).coefficient(1) for h,g in zip(f,base)])
    jac=nmod_mat(list(map(list,zip(*columns))),p)
    assert int(jac.det())==16
    for n in (1,2):
        f,_=native(point)
        step=jac.solve(nmod_mat([[-h.coefficient(n)] for h in f],p))
        point=[v+int(step[i,0])*x**n for i,v in enumerate(point)]
        f,_=native(point)
        assert all(h.value()>=n+1 for h in f)
    assert point[9].coefficient(1)==30 and point[1].coefficient(2)==8
    print("Native ten-row Jacobian mod 37 gives 16; both Hensel steps verified.")
    print("First d coefficient 30, second H coefficient 8, signed x^13 d Y10 limit 9.")


if __name__=='__main__':main()
