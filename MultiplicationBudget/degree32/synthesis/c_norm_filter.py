"""Conormal tests excluding other odd pushforwards at the three C walls.

All small polynomial calculations use F_101. A quartic eliminates the two
remaining nonconstant octic coefficients after four tangent constraints.
"""
from c_wall_duals import P, WITNESS, normal, third_wall, boundary, reduced, red, mul, coef


def trim(c):
    c=[a%P for a in c]
    while c and c[-1]==0:
        c.pop()
    return c


def calc(c,x):
    v=0
    for a in reversed(c):
        v=(v*x+a)%P
    return v


def rem(a,b):
    a=trim(a)
    while len(a)>=len(b):
        k=len(a)-len(b)
        t=a[-1]*pow(b[-1],-1,P)%P
        for i,v in enumerate(b):
            a[k+i]-=t*v
        a=trim(a)
    return a


def gcd(a,b):
    a,b=trim(a),trim(b)
    while b:
        a,b=b,rem(a,b)
    return trim([x*pow(a[-1],-1,P) for x in a])


def interpolate(points):
    c=[]
    basis=[1]
    for x,y in points:
        weight=(y-calc(c,x))*pow(calc(basis,x),-1,P)%P
        c=trim([coef(c,j)+weight*v for j,v in enumerate(basis)])
        basis=trim(mul(basis,[-x,1]))
    return c


def test(j,point):
    ell=normal(j,point)
    y=[red(v) for v in (third_wall(point) if j==4 else boundary(point,j))]
    return conormal_test(ell,y)


def conormal_test(ell,y):
    act=lambda x:sum(a*b for a,b in zip(ell,x))%P
    rows=[[ell[k+i] for k in range(1,7)]+[-ell[8+i]] for i in (0,1,2,4)]
    rr,pv=reduced(rows,6)
    assert len(pv)==4
    free=[i for i in range(6) if i not in pv]
    base=[0]*9
    base[8]=1
    for i,pivot in enumerate(pv):
        base[pivot+1]=rr[i][-1]
    ds=[[0]+[1 if i==f else (-rr[pv.index(i)][f]%P if i in pv else 0)
                for i in range(6)]+[0,0] for f in free]
    aa,bb=act(mul(ds[0],ds[0])),act(mul(ds[1],ds[1]))
    ab=act(mul(*ds))
    delta=(ab**2-aa*bb)%P
    assert pow(delta,(P-1)//2,P)==P-1
    def octic(u,v):
        return [(a+u*d+v*e)%P for a,d,e in zip(base,*ds)]
    def data(c):
        A,B=c[6],c[5]
        k=(y[30]-3*A)*pow(2,-1,P)%P
        l=(y[29]-3*B)*pow(2,-1,P)%P
        d,f=k+A,l+B
        chi=(y[27]-4*A*f-4*B*d+4*A*B-2*d*f)*pow(3,-1,P)%P
        return k,l,(c[3]-chi)%P
    def pair(u,v):
        c=octic(u,v)
        return act(mul(c,c)),data(c)[2]
    def coefficients(u):
        a,b,c=pair(u,0),pair(u,1),pair(u,-1)
        return [(i,(k-l)*pow(2,-1,P)%P,((k+l)*pow(2,-1,P)-i)%P)
                for i,k,l in zip(a,b,c)]
    def elimination(u):
        (a,b,c),(d,e,f)=coefficients(u)
        den=(f*b-c*e)%P
        num=(c*d-f*a)%P
        return (a*den**2+b*num*den+c*num**2)%P,den,num
    rr=interpolate([(u,elimination(u)[0]) for u in range(5)])
    den=interpolate([(u,elimination(u)[1]) for u in range(2)])
    assert coefficients(0)[0][2] and len(rr)==5 and gcd(rr,den)==[1]
    def guards(c):
        k,l,_=data(c)
        h=(c[3]-c[6]*l-c[5]*k+2*k*l)%P
        # rho = sqrt(Yvee/(Cvee)^3), with leading exponent four.
        cr=list(reversed(c))
        c3=mul(mul(cr,cr),cr)
        yr=list(reversed(y))
        q=[]
        for i in range(10):
            q.append((yr[i]-sum(c3[k]*q[i-k] for k in range(1,i+1)))%P)
        rh=[1]
        for i in range(1,10):
            rh.append((q[i]-sum(rh[k]*rh[i-k] for k in range(1,i)))*pow(2,-1,P)%P)
        return h,rh[6],(-(rh[9]+k*rh[7]+l*rh[6])*pow(2,-1,P))%P
    samples=[]
    for u in range(30):
        result,d,n=elimination(u)
        assert calc(rr,u)==result and calc(den,u)==d
        if d:
            h,t6,sigma=guards(octic(u,n*pow(d,-1,P)%P))
            samples.append((u,h*t6*sigma*pow(d,10,P)%P))
    polynomial=interpolate(samples[:21])
    assert all(calc(polynomial,x)==v for x,v in samples)
    assert gcd(rr,polynomial)==[1]
    return delta,rr,len(polynomial)-1


def main():
    for j in (1,2,4):
        p=WITNESS[:]
        p[26]=7
        print("wall",j,"anisotropy and unit guards:",test(j,p))


if __name__=="__main__":
    main()
