"""Lift simple angles at the irreducible cubic half-difference on the singular-prefix chart."""
from flint import nmod_poly, nmod_mat, fmpq_mpoly_ctx


class Rational:
    """Exact small univariate rational functions over the certificate prime."""
    prime=19
    def __init__(self,n=0,d=1):
        if isinstance(n,Rational):
            self.n,self.d=n.n,n.d
            return
        p=self.prime
        self.n=n if isinstance(n,nmod_poly) else nmod_poly([n],p)
        self.d=d if isinstance(d,nmod_poly) else nmod_poly([d],p)
        assert self.d
        g=self.n.gcd(self.d)
        self.n=self.n//g
        self.d=self.d//g
    def __add__(self,z):
        z=Rational(z)
        return Rational(self.n*z.d+z.n*self.d,self.d*z.d)
    __radd__=__add__
    def __neg__(self):
        return Rational(-self.n,self.d)
    def __sub__(self,z):return self+-Rational(z)
    def __rsub__(self,z):return Rational(z)+-self
    def __mul__(self,z):
        z=Rational(z)
        return Rational(self.n*z.n,self.d*z.d)
    __rmul__=__mul__
    def __truediv__(self,z):
        z=Rational(z)
        return Rational(self.n*z.d,self.d*z.n)
    def __rtruediv__(self,z):return Rational(z)/self
    def __pow__(self,k):
        return Rational(self.n**k,self.d**k) if k>=0 else Rational(self.d**(-k),self.n**(-k))
    def value(self):
        if not self.n:return 10**6
        return order(self.n)-order(self.d)
    def coefficient(self,k):
        if not self.n or k<self.value():return 0
        i,j=order(self.n),order(self.d)
        n=k-(i-j)
        a=self.n.right_shift(i);b=self.d.right_shift(j)
        return int((a*b.inverse_series_trunc(n+1))[n])


def order(poly):
    return next(i for i in range(poly.degree()+1) if poly[i])


def native(params,omega):
    # x=(A-Y30/4)/T6; target values are all exact rationals.
    Z=Rational
    a,H,S,w1,v1,r,d=params
    x=Z(nmod_poly([0,1],Z.prime))
    s=S/x**2;w=omega+w1*x;q=w*s
    yy=list(map(Z,[(13+7*n+3*n*n)%97 for n in range(33)]))
    yy[32]=Z(1);yy[31]=yy[10]=Z(0);yy[30]=yy[29]=Z(8);yy[27]=Z(26)
    A=a+2;b=1/a;B=2+b+H*x**5/(10*a)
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
    k6=a/x;k5=(b+x*v1)/x
    tau=series(Z(),Z())[2]
    c,wm,t,hh=series(2*(tau[6]-k6)/3,2*(tau[7]-k5)/3)
    sig=-(t[9]+k*t[7]+l*t[6])/2
    e2=-wm[14]-q*q*hh[6]/2;e1=-wm[15]-q*q*hh[7]/2
    constant=-(wm[17]+q*q*hh[9]/2-l*e2-k*e1)/sig
    original=[wm[12-i]+(q*c[8-i] if i<=8 else Z())+(q*q*hh[4-i]/2 if i<=4 else Z()) for i in range(13)]
    D=original[:];D[4]=r/x**6
    D[2]=original[2]+k*(D[4]-original[4])+(e2+constant*k6/2)/q
    D[1]=original[1]+l*(D[4]-original[4])+(e1+constant*k5/2)/q
    D[0]=d/x**11
    rem=yy[:]
    for n in range(32,11,-1):
        for i in range(12):
            rem[n-12+i]-=rem[n]*D[i]
    for i,c0 in ((6,A),(5,B),(3,chi)):rem[i]-=c0*rem[8]
    eqs=[(h*q*q+2*wm[13])*x**2,rem[6]*x**18,(rem[5]-b*rem[6]/a)*x**17,
         (rem[3]-k*rem[5]-l*rem[6])*x**17,rem[9]*x**14,
         (rem[7]-(A+B*a/b)*rem[9])*x**13,rem[11]*x**8]
    readout=-(rem[10]-a*rem[9]/b)*x**13
    return eqs,readout


def regularity():
    from quartic_zero_quintic import native_support
    from quartic_singular_balanced import rows
    C,rr=native_support(include_tenth=True)
    for i,k,maxdeg in ((0,6,18),(1,6,17),(2,5,14),(3,6,17),(4,5,13),(5,4,8),(6,5,13)):
        exceptions=set()
        for ex in rr[i].to_dict():
            ht,p,r,g,j=map(int,ex[:5]);const=(k-ht-p-2*(r+g+j))//3
            total=11*const+2*p+6*r+4*(g+j)
            if i in (2,4,6) and const==1:assert not r
            if const==0 and total>maxdeg:exceptions.add((ht,p,r,g,j))
        expected={1:{(0,0,3,0,0)},3:{(0,0,3,0,0)},4:{(0,1,2,0,0)},
                  5:{(0,2,1,0,0)},6:{(0,1,2,0,0)}}.get(i,set())
        assert exceptions==expected
    # At deficit 1/s both weak directions have the same normalized
    # amplitude modulo x² and all omitted target coefficients are O(x²).
    # Neither the quartic displacement nor the free constant enters these
    # three coefficient columns, so compute them at zero displacement.
    R,J,((A,B),(K,L))=rows(translated=False,raw_columns=True)
    w,iw,a,u,v,P,Q,K,L=R.gens();args=[w,iw,a,u,u,P,Q,K,L]
    norm=lambda f:(f%(w*iw-1)).compose(*args)
    assert not norm(L*J[10]-K*J[9])
    assert norm(L*J[7]-(L*A+K*B)*J[9])==2*K*L**2*u*u/3
    assert norm(J[9].subs({3:0,4:0}))==L*(16*w*w-20*w-5*iw)/2
    print("Native support and the universal two low-row congruences verified.")


def main():
    regularity()
    Z=Rational
    p=19;x=Z(nmod_poly([0,1],p))
    samples=[(15,[1,9,10,14,0,3,18],17,-1),
             (15,[16,4,15,3,0,14,12],13,-5)]
    for omega,aa,det,lead in samples:
        assert not (16*omega**3-20*omega**2-5)%p and (48*omega**2-40*omega)%p
        point=list(map(Z,aa));eq,y=native(point,omega)
        assert all(f.value()>=1 for f in eq) and y.value()==0 and y.coefficient(0)==lead%p
        cols=[]
        for i in range(7):
            pp=point[:];pp[i]+=x
            ff,_=native(pp,omega)
            assert all(f.value()>=1 for f in ff)
            cols.append([(g-f).coefficient(1) for f,g in zip(eq,ff)])
        m=nmod_mat(list(map(list,zip(*cols))),p)
        assert int(m.det())==det
        v=m.solve(nmod_mat([[-f.coefficient(1)] for f in eq],p))
        pp=[t+int(v[i,0])*x for i,t in enumerate(point)]
        ff,y=native(pp,omega)
        assert all(f.value()>=2 for f in ff) and y.coefficient(0)==lead%p
        print('w, a, determinant, leading Y10:',omega,aa[0],det,lead%p)


if __name__=='__main__':main()
