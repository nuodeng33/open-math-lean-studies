"""Reproduce finite checks for notes 02 and 03. Standard Python 3.10+.
Integer and rational tests are distinguished from finite decimal illustrations.
"""
from fractions import Fraction as Q
from itertools import permutations,product
from decimal import Decimal as D, localcontext
from math import comb, factorial, prod


def lagrange(m):
    x=[3**j for j in range(m)]
    c=[prod(Q(-v,t-v) for v in x if v!=t) for t in x]
    assert sum(c)==1 and all(abs(a)>2*abs(b) for a,b in zip(c,c[1:]))
    assert all(sum(a*b**k for a,b in zip(c,x))==0 for k in range(1,m))
    assert sum(a*b**m for a,b in zip(c,x))==(-1)**(m-1)*prod(x)
    return c


def depth(c):
    from math import lcm
    den=lcm(*(Q(a).denominator for a in c))
    c=[int(a*den) for a in c]
    m=len(c)
    c.append(-sum(c))
    n=(1<<(m+1))-1
    sums,best,ways=([0]*n for _ in range(3))
    for z in range(1,n):
        a=z&-z
        sums[z]=sums[z-a]+c[a.bit_length()-1]
        assert sums[z]!=0
        if z==a:
            ways[z]=1
            continue
        t=z
        while t:
            prev=z-(t&-t)
            flips=best[prev]+int((sums[z]>0)!=(sums[prev]>0))
            if flips>best[z]:
                best[z],ways[z]=flips,0
            if best[z]==flips:
                ways[z]+=ways[prev]
            t&=t-1
    opts=[n-(1<<j) for j in range(m+1)]
    k=max(best[z] for z in opts)
    count=sum(ways[z] for z in opts if best[z]==m-1)
    assert count%2==0
    return k+1,count//2


def direct(c):
    from itertools import accumulate
    c=list(c)
    n=len(c)
    den=prod(Q(a).denominator for a in c)
    z=[int(a*den) for a in c+[-sum(c)]]
    k=cnt=0
    for order in permutations(z):
        s=list(accumulate(order[:-1]))
        f=sum(u*v<0 for u,v in zip(s,s[1:]))
        k=max(k,f)
        if f==n-1:
            cnt+=1
    return k+1,cnt//2


def powers(n,d):
    if n==1:
        yield (d,)
    else:
        for j in range(d+1):
            for a in powers(n-1,d-j):
                yield (j,)+a


def degree_piece(c,d):
    n=len(c)
    pivots={}
    # Row space of all monomial multiples of the power-sum equations.
    for k in range(1,min(n,d)+1):
        for q in powers(n,d-k):
            row={tuple(z+k*int(i==j) for i,z in enumerate(q)):Q(v) for j,v in enumerate(c)}
            while row:
                j=min(row)
                if j not in pivots:
                    pivots[j]={k:v/row[j] for k,v in row.items()}
                    break
                t=row[j]
                for a,b in pivots[j].items():
                    row[a]=row.get(a,0)-t*b
                    if not row[a]:
                        del row[a]
    return comb(n+d-1,d)-len(pivots)


def hilbert(c):
    n=len(c)
    H=[degree_piece(c,d) for d in range(2+n*(n-1)//2)]
    expected=[0]*len(H)
    for pattern in product(*(range(i) for i in range(1,n+1))):
        expected[sum(pattern)] +=1
    assert H==expected and sum(H)==factorial(n)
    return H[:-1]


def eulerian(n):
    A=[1]
    for k in range(1,n+1):
        value=sum(t*(-2)**i for i,t in enumerate(A))
        assert value%2==1
        yield Q(2**(k+2)*value,3**(k+1))
        B=[0]*(len(A)+1)
        for i,a in enumerate(A):
            B[i]+=(1+i)*a
            B[i+1]+=(k-i)*a
        A=B


def jets(n):
    # Independent Taylor series via y'=1-y^2.
    T=[Q(1,3)]
    for i,g in enumerate(eulerian(n)):
        y=(Q(int(i==0))-sum(v*w for v,w in zip(T,T[::-1])))/(i+1)
        T.append(y)
        assert g==y*factorial(i+1) and y
    return T


def moment(c,v,k):
    return sum(x*y**k for x,y in zip(c,v))


def curve(c,v):
    # Decimal ratios are illustrations, not the proof of the contact order.
    k=next(k for k in range(1,len(c)+1) if moment(c,v,k))
    with localcontext() as ctx:
        ctx.prec=130
        def loss(a):
            total=D(0)
            for x in range(1,8):
                val=D(0)
                for coeff,point in zip(c,v):
                    h=(D(2)*a*D(x)*point).exp()
                    val+=D(coeff)*4*(h-1)/(3*(2*h+1))
                total+=val*val
            return total
        t=D("1e-9")
        r=loss(t)/loss(t/10)
        assert abs(r/D(10**(2*k))-1)<D("1e-5")
        print(" Decimal loss ratio, t=10^-9 versus 10^-10:",format(r,".10f"))


def power(m,nu):
    q=[Q(k-1,4)+Q(m,2*k) for k in range(1,nu+1)]
    return min(q),q.count(min(q))-1


def main():
    print("Exact: tanh derivatives 1 through 32 checked by two recurrences.")
    assert jets(32)[2]==Q(-8,27)
    for m in range(2,15):
        w=lagrange(m)
        assert depth(w)==(m,2**((m-1)//2))
        assert depth(list(map(abs,w)))==(2,int(m==2))
        if m<=7:
            assert depth(w)==direct(w)
            for s in product([1,-1],repeat=m-1):
                v=[1]+[3**(j+1)*x for j,x in enumerate(s)]
                if m<=5:
                    assert depth(v)==direct(v)
        if m in [2,3,4,5,6,7,8,10,12,14]:
            l,d=power(m,m)
            print(" m",m,"real deepest rays",depth(w)[1],"complex",(factorial(m-1)),
                  "volume exponent",l,"log power",d)
    print("Exact: direct permutations through m=7 for signed interpolation; sign variants through m=5.")
    assert lagrange(3)==[Q(27,16),Q(-12,16),Q(1,16)]
    for m in range(2,5):
        a=lagrange(m)
        print(" Hilbert layers",m,hilbert(a))
        assert hilbert(list(map(abs,a)))==hilbert(a)
    for c,v in [([27,12,1],[0,1,-12]),([27,-12,1],[1,3,9]),
                ([27,-12,1],[11,21,-45])]:
        print("moments",c,v,[moment(c,v,k) for k in (1,2,3)],"volume",power(3,depth(c)[0]))
        curve(c,v)
    print("PASS: finite checks and decimal illustrations.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    main()
