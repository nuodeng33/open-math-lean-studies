"""Parabolic Sym^5 traces. Integer convolution on the additive field group."""
from pathlib import Path
import runpy
import decimal
base=runpy.run_path(str(Path(__file__).with_name("cube-tate.py")))
globals().update({name:base[name] for name in ("prime","primitive","D","evaluate","norm","cycl","conv","quo","plus","np","math")})
def convolution(A,B,p,r):
    # Each coefficient <= 12*p^r. Pad to prevent carries in both directions.
    b=2*p-1
    q=p**r
    width=len(str(12*q))
    def pack(a):
        v=np.zeros([b]*r,dtype=np.int8)
        v[(slice(p),)*r]=a.reshape([p]*r)
        text=bytes((v.reshape(-1)[::-1]+48).tolist()).decode('ascii')
        return decimal.Decimal(('0'*(width-1)).join(text))
    size=width*b**r
    with decimal.localcontext() as ctx:
        ctx.prec=size+2
        ctx.Emax=size+2
        ctx.traps[decimal.Inexact]=True
        s=format(pack(A)*pack(B),'f').zfill(size)
    assert len(s)==size
    t=np.frombuffer(s.encode('ascii'),dtype='S'+str(width)).astype(np.int64)[::-1].reshape([b]*r)
    for i in range(r):
        t=np.moveaxis(t,i,0)
        t[:p-1]+=t[p:]
        t=np.moveaxis(t[:p],0,i)
    return t.reshape(-1)

def field(p,r):
    if r==1: return np.array([0])
    if r==2: return np.array([-primitive(p),0])
    if r==3:
        for b in range(p):
            for a in range(1,p):
                if all((x**3+b*x+a)%p for x in range(p)):
                    return np.array([a,b,0])
    raise ValueError()

def traces(p,r,d):
    assert r in (1,2,3) and prime(p) and (p-1)%d==0 and 3<p<=150
    q=p**r
    assert 5<=p<=43 and q<=79507
    g=primitive(p)
    idx=np.zeros(p,dtype=np.int64)
    for j in range(p-1):idx[pow(g,j,p)]=j
    leg=1-2*(idx%2)
    leg[0]=0
    rel=field(p,r)
    def decomp(t):
        return [t//p**j%p for j in range(r)]
    def comp(t):
        return sum(p**j*u for j,u in enumerate(t))
    def prod(A,B):
        u=[0]*(2*r-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):u[i+j]+=a*b
        for i in range(r-2,-1,-1):
            for j in range(r):u[i+j]-=rel[j]*u[r+i]
        return [x%p for x in u[:r]]
    def norm(t):
        if r==1:return t[0]%p
        if r==2:return (t[0]**2+rel[0]*t[1]**2)%p
        a,b,c=t; u,v,_=rel
        return (a*((a-c*v)**2+b*(b*v+c*u))+c*u*(b*(a-c*v)+c*(b*v+c*u))-b*u*(b*b-c*(a-c*v)))%p

    X=decomp(np.arange(q,dtype=np.int64))
    qleg=leg[norm(X)]
    assert qleg[0]==0 and np.all(np.abs(qleg[1:])==1) and qleg.sum()==0
    C=(-27*pow(4,-1,p))%p
    Z=[u*C%p for u in X]
    Z[0]=(Z[0]+C)%p
    signs=leg[norm(Z)]
    val=prod(prod(X,X),X)
    exp=q-2
    while exp:
        if exp&1:val=prod(val,Z)
        Z=prod(Z,Z)
        exp>>=1
    points=comp([(-u)%p for u in val])
    w=np.zeros(q,dtype=np.int64)
    np.add.at(w,points,signs)
    assert w.sum()==0 and np.max(np.abs(w))<=3
    # sum S(z) chi(v-z) = convolution(S+3,chi+1)-3q
    a=3*q-int(leg[-1])**r-convolution(w+3,qleg+1,p,r)
    assert np.max(a*a)<=4*q
    a[0]=a[1]=0
    vals=a**5-4*q*a**3+3*q*q*a
    t=np.zeros(d,dtype=np.int64)
    np.add.at(t,idx[norm(X)]%d,-vals)
    t[0]-=int(leg[-2])**r
    return list(map(int,t))

def rem(a,b,l):
    f=[j%l for j in a]
    while len(f)>=len(b):
        j=len(f)-len(b)
        t=f[-1]*pow(b[-1],-1,l)%l
        for i,x in enumerate(b):f[i+j]=(f[i+j]-x*t)%l
        f.pop()
    while f and not f[-1]:f.pop()
    return f

def gcd(a,b,l):
    while b:a,b=b,rem(a,b,l)
    return a

def irr(h,l):
    x=[0,1];k=l*l;z=[1]
    while k:
        if k&1:z=rem(base["conv"](z,x),h,l)
        x=rem(base["conv"](x,x),h,l)
        k>>=1
    u=rem(base["plus"](z,[0,l-1]),h,l)
    return len(gcd(h,u,l))==1

def char(t,p,m,z):
    # test modulo an odd integer prime to 6 p
    a,b,c=[evaluate(z,m,s) for s in t]
    A,B=[evaluate(pow(z,-1,m),m,s) for s in t[:2]]
    B=(A*A-B)*pow(2,-1,m)%m
    if math.gcd(B,m)!=1:return
    e2=(a*a-b)*pow(2,-1,m)%m
    e3=(a**3-3*a*b+2*c)*pow(6,-1,m)%m
    e5=e3*pow(p,12,m)*pow(B,-1,m)%m
    e4=A*e5*pow(p,-6,m)%m
    return [(-e5)%m,e4,(-e3)%m,e2,(-a)%m,1]

def primitiveD(d,l):
    j=2
    while True:
        z=pow(j,(l-1)//d,l)
        if all(pow(z,d//q,l)!=1 for q in range(2,d+1) if d%q==0 and prime(q)):return z
        j+=1


def normdisc(d,p,t):
    P=cycl(d)
    def mul(a,b):return quo(conv(a,b),P)[1]
    def neg(a):return [-x for x in a]
    def star(a):
        b=[0]*d
        for j,v in enumerate(a): b[(-j)%d]+=v
        return b
    a,b,c=t
    B=plus(conv(a,a),neg(b));assert all(x%2==0 for x in B); B=[x//2 for x in B]
    C=plus(conv(a,B),neg(conv(b,a)),c)
    # coefficients may only divide after folding by d
    C=star(star(C))
    assert all(x%3==0 for x in C); C=[x//3 for x in C]
    A=star(B)
    R=[A,neg(mul(a,A)),mul(A,B),neg(mul(A,C)),mul([p**6],mul(star(a),C)),mul([-p**12],C)]
    H=[[v*(5-j) for v in R[j]] for j in range(5)]
    cur={0:[1]}
    for row in range(9):
        nets={}
        for cols,prod in cur.items():
            for j,e in enumerate(R if row<4 else H):
                pos=j+(row if row<4 else row-4)
                if cols>>pos&1:continue
                par=(cols>>pos).bit_count()&1
                key=cols|(1<<pos)
                nets[key]=plus(nets.get(key,[0]),mul(prod, neg(e) if par else e))
        cur=nets
    num=norm(cur[511],P);den=norm(A,P)**9
    assert num%den==0
    return num//den

def verify():
    for d,p,m,k in [[3,7,31,13],[7,29,43,43],[8,17,89,73],[10,11,61,41],[12,13,181,37],[15,31,571,181],[18,19,109,73],[20,41,61,61],[42,43,211,127]]:
        assert all(prime(l) for l in [p,m,k])
        assert all(l%d==1 for l in [p,m,k]) and m!=p and k!=p
        t=[traces(p,r,d) for r in [1,2,3]]
        P=cycl(d)
        assert norm(t[0],P)%p**(3*(len(P)-1))
        z=primitiveD(d,m)
        h=char(t,p,m,z)
        assert h and irr(h,m)
        Q=normdisc(d,p,t)
        assert Q>0 and math.isqrt(Q)**2==Q
        n=math.isqrt(Q)
        for l in (2,3,5,7):
            if (6*d)%l:continue
            while n%l==0:n//=l
        assert math.gcd(n,6*d)==1 and math.isqrt(n)**2<n
        w=primitiveD(d,k)
        ratios=set()
        for i in range(1,d):
            if math.gcd(i,d)!=1:continue
            u=char(t,p,k,pow(w,i,k))
            ratios.add(pow(u[4],5,k)*pow(u[0],-1,k)%k)
        assert len(ratios)==len(P)-1
        print(d,p,m,k,'; split',z,h,'; norm digits',len(str(n)),'; ratios',sorted(ratios))

if __name__=="__main__":
    if not __debug__:raise RuntimeError("asserts required")
    verify()
