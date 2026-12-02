"""A-chart inverse in five physical-prefix coordinates, over the rationals."""
from fractions import Fraction as Q
from bc_common import src, add, mul, scale, coef


def monic(degree, data):
    return add(src.mono(degree,Q(1)),*(src.mono(i,Q(c)) for i,c in data.items()))


def square(p):
    return mul(p,p)


def series_at(a, head, j):
    return a[head-j] if j<=head else Q(0)


def polynomial_part(a, head):
    return list(reversed(a[:head+1]))


class PrefixInverse:
    """The square root is a Laurent series at infinity; only 22 entries are needed."""
    def __init__(self,y,five):
        self.y = y
        A,B,d,f,omega = map(Q,five)
        self.omega = omega
        n = 21
        W = src.ssqrt(src.reverse_series(y,32,n))
        S = polynomial_part(W,16)
        k,l = coef(S,14)-d,coef(S,13)-f
        g = coef(S,11)-d*l-f*k
        chi = g-A*f-B*d+2*A*B
        self.c = c = monic(8,{6:A,5:B,3:chi})
        self.l = L = monic(4,{2:k,1:l})
        t = monic(12,{10:d,9:f,7:g})
        alpha = coef(S,12)-coef(mul(t,L),12)-omega
        self.alpha = alpha
        for j in (10,9,7):
            value = coef(S,j)-coef(add(mul(t,L),scale(omega,mul(c,L)),scale(alpha,t)),j)
            t = add(t,src.mono(j-4,value))
        self.t = t
        self.hp = chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
        self.hl = chi-A*l-B*k+2*k*l
        self.h2 = g-2*d*l-2*f*k+6*k*l
        self.nu = [coef(mul(c,L),j)-coef(t,j) for j in (10,9,7)]
        cw,tw = src.reverse_series(c,8,n),src.reverse_series(t,12,n)
        tt = src.smul(tw,tw)
        self.series = [
            (W,16), (src.sdiv(tt,W),8), (src.sdiv(src.smul(tw,cw),W),4),
            (src.sdiv(src.smul(cw,cw),W),0),
            (src.sdiv(src.smul(tt,tt),src.smul(src.smul(W,W),W)),0)]
        def lam(pair):
            a,head=pair
            return series_at(a,head,-5)+l*series_at(a,head,-2)+k*series_at(a,head,-3)
        self.lambdas = list(map(lam,self.series))
        assert self.lambdas[-2:] == [self.hp,self.h2]
        assert series_at(self.series[2][0],4,-1)==self.hl
        self.j0 = -series_at(W,16,-1)/self.hl
        self.j1 = -series_at(self.series[1][0],8,-1)/(2*self.hl)

    def cubic(self,K):
        A,B,C,D,E = self.lambdas
        J = self.j0+self.j1*K
        return K*A+K*K*B/2+K*J*C+J*J*D/2-K**3*E/8

    def low(self,K,r):
        K,r = Q(K),Q(r)
        J = self.j0 + self.j1*K
        weights = [1,K/2,J,J*J/(2*K),-K*K/8]
        def val(j):
            return sum(w*series_at(a,head,j) for w,(a,head) in zip(weights,self.series))
        eta = [0,-val(-3),-val(-2)]
        m = add([val(j) for j in range(17)],[r])
        au = add(scale(K,self.t),scale(J,self.c),scale(r,self.l),eta)
        rest = add(self.y,scale(-1,square(m)),scale(1/K,square(au)))
        assert len(rest)<=13
        rest = add(rest,scale(-coef(rest,12),self.t))
        rest = add(rest,scale(-coef(rest,8),self.c))
        return [coef(rest,j) for j in (11,10,9,7,6,5,3)],m,au

    def row_polys(self,K):
        _,v10,v9,v7,*_ = self.low(K,0)[0]
        a,b,c = self.nu
        return K*K*(a*v9-b*v10),K*K*(a*v7-c*v10)


def interpolate(values,start=0):
    xs = [Q(i+start) for i in range(len(values))]
    out = []
    for i,xi in enumerate(xs):
        base = [Q(values[i])]
        for j,xj in enumerate(xs):
            if i!=j:
                base=scale(1/(xi-xj),mul(base,[-xj,1]))
        out=add(out,base)
    return out


def divrem(a,b):
    return src.divide(a,scale(1/b[-1],b))[1]


def gcd(a,b):
    while b:
        a,b=b,divrem(a,b)
    return scale(1/a[-1],a)


def main():
    c=monic(8,{6:2,5:-1,3:2})
    t=monic(12,{10:1,9:3,7:11,6:-3,5:2,3:2})
    l=monic(4,{2:2,1:-3})
    m=add(mul(add(t,scale(3,c),[0,-3,1,0,-2]),l),scale(4,t),scale(-2,c),[5,-2,3,0,1])
    u=add(scale(2,t),scale(-1,c),[0,4,-2,0,3])
    y=add(square(m),scale(-1,square(u)),scale(2,t),scale(3,c),[2,1,-1,0,2])
    inv=PrefixInverse(y,(2,-1,1,3,3))
    assert (inv.c,inv.t,inv.l)==(c,t,l)
    assert (inv.hp,inv.hl,inv.h2)==(-15,-2,-31)
    K,r=Q(4),Q(6)
    zeros,mean,scaled_u=inv.low(K,r)
    assert zeros==[0]*7 and mean==m and scaled_u==scale(2,u)
    eq=interpolate([inv.cubic(Q(k)) for k in range(4)])
    assert eq[3]==-inv.h2/8 and eq[0]==inv.hp*inv.j0**2/2
    assert inv.cubic(K)==0
    gs=[interpolate([inv.row_polys(Q(k))[j] for k in range(1,6)],1) for j in (0,1)]
    for k in (Q(-3),Q(7),Q(5,2)):
        assert [sum(a*k**i for i,a in enumerate(g)) for g in gs]==list(inv.row_polys(k))
        v=inv.low(k,0)[0]
        w=inv.low(k,1)[0]
        J=inv.j0+inv.j1*k
        assert [w[i]-v[i] for i in (1,2,3)]==[2*(J/k-inv.omega)*v for v in inv.nu]
        assert v[0]==2*inv.cubic(k)/k
    result=gcd(eq,gs[0])
    assert result==[-4,1] and gcd(result,gs[1])==result
    print("A: cubic",eq,"guards hpre,hL,h2",inv.hp,inv.hl,inv.h2)
    print("other two degrees:",[len(p)-1 for p in gs],"; monic gcd K-4; r=6")


if __name__=="__main__":
    main()
